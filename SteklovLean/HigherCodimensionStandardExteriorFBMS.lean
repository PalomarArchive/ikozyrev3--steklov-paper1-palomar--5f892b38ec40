module

public import SteklovLean.HigherCodimensionConformalCoordinateHarmonic

@[expose] public section

/-!
# Exterior free-boundary minimal surfaces in the literal standard model

The article-facing conformal and spectral APIs use the model with corners
`𝓡∂ 2` literally.  The older full-chart geometry was stated for the
definitionally different model `(𝓡∂ 2).transContinuousLinearEquiv e`.
This file proves the short boundary-chart construction directly in the
standard model, avoiding dependent casts of tangent spaces and immersions.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Bundle Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.HigherCodimensionStandardExteriorFBMS

open FullChartAffineWeakJet
open HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionMinimalCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionLeviCivita
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry
open HigherCodimensionConformalCoordinateHarmonic

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

abbrev identityEquiv : Model2 ≃L[ℝ] Model2 :=
  ContinuousLinearEquiv.refl ℝ Model2

abbrev standardBasis : Module.Basis (Fin 2) ℝ Model2 :=
  halfSpaceBasis identityEquiv

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-! ## The centered standard boundary chart -/

/-- The inverse extended chart, translated so that its boundary point is at zero. -/
def centeredExtChartInv (p : M) (y : Model2) : M :=
  (extChartAt (𝓡∂ 2) p).symm (extChartAt (𝓡∂ 2) p p + y)

@[simp] theorem centeredExtChartInv_zero (p : M) : centeredExtChartInv p 0 = p := by
  rw [centeredExtChartInv, add_zero]
  exact (extChartAt (𝓡∂ 2) p).left_inv (mem_extChartAt_source p)

/-- Translation by a standard boundary-chart center preserves the half-space. -/
theorem centeredExtChart_shift_mapsTo (p : M)
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    MapsTo (fun y : Model2 ↦ extChartAt (𝓡∂ 2) p p + y)
      (range (𝓡∂ 2)) (range (𝓡∂ 2)) := by
  have hz := hp
  change extChartAt (𝓡∂ 2) p p ∈ frontier (range (𝓡∂ 2)) at hz
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hz
  intro y hy
  rw [range_modelWithCornersEuclideanHalfSpace] at hy ⊢
  change 0 ≤ (extChartAt (𝓡∂ 2) p p + y).ofLp 0
  have hz0 : (extChartAt (𝓡∂ 2) p p).ofLp 0 = 0 := hz.symm
  rw [PiLp.add_apply, hz0, zero_add]
  exact hy

variable [IsManifold (𝓡∂ 2) 1 M]

/-- The centered inverse standard chart has identity within derivative. -/
theorem centeredExtChartInv_hasMFDerivWithinAt_id
    (p : M) (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    HasMFDerivWithinAt 𝓘(ℝ, Model2) (𝓡∂ 2) (centeredExtChartInv p)
      (range (𝓡∂ 2)) 0 (ContinuousLinearMap.id ℝ Model2) := by
  let c : Model2 := extChartAt (𝓡∂ 2) p p
  let shift : Model2 → Model2 := fun y ↦ c + y
  have hshiftF : HasFDerivWithinAt shift (ContinuousLinearMap.id ℝ Model2)
      (range (𝓡∂ 2)) 0 := by
    simpa [shift, c] using
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Model2)).const_add c).hasFDerivWithinAt
  have hshift := hshiftF.hasMFDerivWithinAt
  have hinv : HasMFDerivWithinAt 𝓘(ℝ, Model2) (𝓡∂ 2)
      (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2)) c
      (ContinuousLinearMap.id ℝ Model2) := by
    have hd := (mdifferentiableWithinAt_extChartAt_symm
      (I := (𝓡∂ 2)) (x := p) (mem_extChartAt_target p)).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm] at hd
    simpa [c] using! hd
  have hmaps : range (𝓡∂ 2) ⊆ shift ⁻¹' range (𝓡∂ 2) := by
    intro y hy
    exact centeredExtChart_shift_mapsTo p hp hy
  have hinv0 : HasMFDerivWithinAt 𝓘(ℝ, Model2) (𝓡∂ 2)
      (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2)) (shift 0)
      (ContinuousLinearMap.id ℝ Model2) := by
    rw [show shift 0 = c by simp [shift]]
    exact hinv
  have hcomp := HasMFDerivWithinAt.comp 0 hinv0 hshift hmaps
  simpa [centeredExtChartInv, shift, c] using! hcomp

/-- The derivative of the immersion in the centered standard chart is its
intrinsic ambient differential. -/
theorem immersion_centeredExtChartInv_hasFDerivWithinAt
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M)
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv p)
      (ambientDifferential F p) (range (𝓡∂ 2)) 0 := by
  have hinv := centeredExtChartInv_hasMFDerivWithinAt_id p hp
  have hF : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (AmbientN n)) F.toFun p
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, (AmbientN n)) F.toFun p) :=
    (F.contMDiff_two.mdifferentiableAt (by norm_num)).hasMFDerivAt
  have hF0 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (AmbientN n)) F.toFun
      (centeredExtChartInv p 0)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, (AmbientN n)) F.toFun p) := by
    rw [centeredExtChartInv_zero]
    exact hF
  have hmaps : range (𝓡∂ 2) ⊆
      centeredExtChartInv p ⁻¹' (Set.univ : Set M) := by
    intro y hy
    trivial
  have hcomp := HasMFDerivWithinAt.comp 0 hF0.hasMFDerivWithinAt hinv hmaps
  simpa [ambientDifferential] using! hcomp.hasFDerivWithinAt

/-- Nonnegative multiples of a standard half-space vector remain in the model. -/
theorem nonnegative_ray_mem_model {v : Model2} (hv : v ∈ range (𝓡∂ 2))
    {t : ℝ} (ht : 0 ≤ t) : t • v ∈ range (𝓡∂ 2) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
  change 0 ≤ (t • v).ofLp 0
  simpa only [PiLp.smul_apply, smul_eq_mul] using
    mul_nonneg ht (show 0 ≤ v.ofLp 0 from hv)

/-- The centered standard chart ray has the prescribed immersed derivative. -/
theorem immersion_ray_hasDerivWithinAt
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M)
    (hp : (𝓡∂ 2).IsBoundaryPoint p)
    (v : Model2) (hv : v ∈ range (𝓡∂ 2)) :
    HasDerivWithinAt (fun t : ℝ ↦ F.toFun (centeredExtChartInv p (t • v)))
      (ambientDifferential F p v) (Ici 0) 0 := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ t • v) v (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt
  have hd := immersion_centeredExtChartInv_hasFDerivWithinAt F p hp
  have hd0 : HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv p)
      (ambientDifferential F p) (range (𝓡∂ 2)) ((0 : ℝ) • v) := by
    simpa using hd
  have hc := hd0.comp_hasDerivWithinAt 0 hline
    (fun t ht ↦ nonnegative_ray_mem_model hv ht)
  simpa only [Function.comp_def] using! hc

/-- An exterior local minimum restricts to every inward standard chart ray. -/
theorem immersion_ray_exterior_domain
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M)
    (v : Model2) (hv : v ∈ range (𝓡∂ 2))
    (hext : IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv p y)‖ ^ 2)
      (range (𝓡∂ 2)) 0) :
    IsLocalMinOn
      (fun t : ℝ ↦ ‖F.toFun (centeredExtChartInv p (t • v))‖ ^ 2)
      (Ici 0) 0 := by
  have hlocal : IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv p y)‖ ^ 2)
      (range (𝓡∂ 2)) ((0 : ℝ) • v) := by
    simpa using hext
  exact hlocal.comp_continuousOn
    (g := fun t : ℝ ↦ t • v)
    (fun t ht ↦ nonnegative_ray_mem_model hv ht)
    (continuous_id.smul continuous_const).continuousOn (by simp)

/-! ## The inward metric conormal -/

/-- At a standard chart center, the metric conormal has negative first model
coordinate. -/
theorem conormal_normal_neg
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M) :
    coordinateFrame identityEquiv (conormal F standardBasis p p) 0 < 0 := by
  have ha (i : Fin 2) :
      axis (I := (𝓡∂ 2)) standardBasis p i p = standardBasis i := by
    rw [show axis (I := (𝓡∂ 2)) standardBasis p i p =
        chartFrameFib (𝓡∂ 2) p p (standardBasis i) by
      exact (DFunLike.congr_fun
        (chartFrame_eq_symmL (𝓡∂ 2)
          (mem_chart_source (EuclideanHalfSpace 2) p)) (standardBasis i)).symm]
    change chartFrame (𝓡∂ 2) p p (standardBasis i) = _
    rw [chartFrame_center]
    rfl
  rw [conormal_eq_coefficients]
  simp only [ha]
  change coordinateFrame identityEquiv
    (conormalCoeff F standardBasis p 0 p • (standardBasis 0 : Model2) +
      conormalCoeff F standardBasis p 1 p • (standardBasis 1 : Model2)) 0 < 0
  rw [map_add, map_smul, map_smul, coordinateFrame_basis, coordinateFrame_basis]
  change conormalCoeff F standardBasis p 0 p * 1 +
    conormalCoeff F standardBasis p 1 p * 0 < 0
  simpa [conormalCoeff] using
    (neg_neg_of_pos (normalScale_pos F standardBasis p p
      (mem_chart_source (EuclideanHalfSpace 2) p)))

/-- The opposite conormal is a genuine inward velocity in the literal model. -/
theorem neg_conormal_mem_model
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M) :
    -conormal F standardBasis p p ∈ range (𝓡∂ 2) := by
  have hmem (v : Model2) : v ∈ range (𝓡∂ 2) ↔
      0 ≤ coordinateFrame identityEquiv v 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  apply (hmem (-conormal F standardBasis p p)).mpr
  have hneg (v : Model2) :
      coordinateFrame identityEquiv (-v) 0 =
        -(coordinateFrame identityEquiv v 0) := by
    rw [map_neg, Pi.neg_apply]
  exact (hneg (conormal F standardBasis p p)).symm ▸
    le_of_lt (neg_pos.mpr (conormal_normal_neg F p))

/-- The standard inverse-chart ray opposite to the conormal points inward
with the expected ambient velocity. -/
theorem immersed_inward_ray_hasDerivWithinAt
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M)
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ F.toFun
        (centeredExtChartInv p (t • -conormal F standardBasis p p)))
      (-ambientDifferential F p (conormal F standardBasis p p))
      (Ici 0) 0 := by
  simpa only [map_neg] using! immersion_ray_hasDerivWithinAt F p hp
    (-conormal F standardBasis p p) (neg_conormal_mem_model F p)

/-- The geometric sphere and exterior hypotheses construct the intrinsic
point data consumed by the coordinate and spectral APIs. -/
noncomputable def boundaryPointDataOfGeometry
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (p : M)
    (hp : (𝓡∂ 2).IsBoundaryPoint p)
    (hunit : ‖F.toFun p‖ = 1)
    (horth : ∀ w : AmbientN n, (inner ℝ (F.toFun p) w : ℝ) = 0 →
      (inner ℝ (ambientDifferential F p (conormal F standardBasis p p)) w : ℝ) = 0)
    (hext : IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv p y)‖ ^ 2)
      (range (𝓡∂ 2)) 0) :
    IntrinsicExteriorFreeBoundaryPointData F p where
  outwardConormal := conormal F standardBasis p p
  position_unit := hunit
  conormal_induced_unit := conormal_unit F standardBasis p p
    (mem_chart_source (EuclideanHalfSpace 2) p)
  freeBoundary_orthogonal := horth
  inwardCurve := fun t : ℝ ↦
    centeredExtChartInv p (t • -conormal F standardBasis p p)
  inwardCurve_zero := by
    simpa only [zero_smul] using! centeredExtChartInv_zero p
  inwardCurve_ambient_hasDerivWithinAt :=
    immersed_inward_ray_hasDerivWithinAt F p hp
  exterior_domain := immersion_ray_exterior_domain F p
    (-conormal F standardBasis p p) (neg_conormal_mem_model F p) hext

/-! ## The literal global article structure -/

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- The definition of an exterior free-boundary minimal surface, with the
immersion and every manifold object living over the literal model `𝓡∂ 2`.
Coordinate harmonicity and the sign of the boundary equation are conclusions,
not fields. -/
structure ExteriorFBMS (F : C2Immersion n (M := M) (𝓡∂ 2)) where
  smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, AmbientN n) ∞ F.toFun
  proper : IsProperMap F.toFun
  surface_dim : Module.finrank ℝ Model2 = 2
  minimal : IsMinimalImmersion F surface_dim
  exterior : ∀ p : M, 1 ≤ ‖F.toFun p‖
  sphere_preimage : ∀ p : M,
    ‖F.toFun p‖ = 1 ↔ p ∈ (𝓡∂ 2).boundary M
  freeBoundary_orthogonal :
    ∀ p ∈ (𝓡∂ 2).boundary M, ∀ w : AmbientN n,
      (inner ℝ (F.toFun p) w : ℝ) = 0 →
        (inner ℝ (ambientDifferential F p
          (conormal F standardBasis p p)) w : ℝ) = 0
  boundary_on_component : ∀ p : M,
    ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary M

namespace ExteriorFBMS

variable {F : C2Immersion n (M := M) (𝓡∂ 2)} (G : ExteriorFBMS F)

include G

/-- Every boundary point maps to the unit sphere. -/
theorem position_unit {p : M} (hp : p ∈ (𝓡∂ 2).boundary M) :
    ‖F.toFun p‖ = 1 :=
  (G.sphere_preimage p).mpr hp

/-- The global exterior condition gives the required centered local minimum. -/
theorem centeredExterior_isLocalMinOn {p : M}
    (hp : p ∈ (𝓡∂ 2).boundary M) :
    IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv p y)‖ ^ 2)
      (range (𝓡∂ 2)) 0 := by
  apply IsMinOn.localize
  intro y _hy
  change ‖F.toFun (centeredExtChartInv p 0)‖ ^ 2 ≤
    ‖F.toFun (centeredExtChartInv p y)‖ ^ 2
  rw [centeredExtChartInv_zero, G.position_unit hp]
  have h := G.exterior (centeredExtChartInv p y)
  nlinarith [norm_nonneg (F.toFun (centeredExtChartInv p y))]

/-- The global article hypotheses construct exact standard-model point data
at every boundary point. -/
noncomputable def boundaryPointData (p : M)
    (hp : p ∈ (𝓡∂ 2).boundary M) :
    IntrinsicExteriorFreeBoundaryPointData F p :=
  boundaryPointDataOfGeometry F p hp (G.position_unit hp)
    (G.freeBoundary_orthogonal p hp) (G.centeredExterior_isLocalMinOn hp)

@[simp] theorem boundaryPointData_outwardConormal (p : M)
    (hp : p ∈ (𝓡∂ 2).boundary M) :
    (G.boundaryPointData p hp).outwardConormal =
      conormal F standardBasis p p :=
  rfl

/-- Both conclusions of the paper's coordinate lemma follow on the literal
standard model from the global geometric structure. -/
theorem linearCoordinate_harmonic_and_freeBoundary (a : AmbientN n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨g.toRiemannianMetric⟩
    (∀ p : M, CovariantHessian.laplacian (𝓡∂ 2)
        (inducedLeviConnection F) (linearCoordinate F a) p = 0) ∧
      ∀ p (hp : p ∈ (𝓡∂ 2).boundary M),
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (linearCoordinate F a) p
          (conormal F standardBasis p p) = -linearCoordinate F a p := by
  simpa only [G.boundaryPointData_outwardConormal] using
    (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_freeBoundary
      F G.surface_dim G.minimal (fun p hp ↦ G.boundaryPointData p hp) a)

end ExteriorFBMS

end SteklovLean.HigherCodimensionStandardExteriorFBMS

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMS.boundaryPointDataOfGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMS.boundaryPointDataOfGeometry

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMS.ExteriorFBMS.boundaryPointData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMS.ExteriorFBMS.boundaryPointData

/-- info: 'SteklovLean.HigherCodimensionStandardExteriorFBMS.ExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionStandardExteriorFBMS.ExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary
