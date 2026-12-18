module

public import SteklovLean.HigherCodimensionFullChartMetricConormal
public import SteklovLean.AdaptedHalfSpaceBoundaryAtlas

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
namespace SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry

variable {n : ℕ}
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric FullChartAffineWeakJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The actual inverse chart centered at its boundary point. -/
def centeredExtChartInv (p : M) (y : E) : M :=
  (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p).symm
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p p + y)

@[simp] theorem centeredExtChartInv_zero (p : M) : centeredExtChartInv e p 0 = p := by
  rw [centeredExtChartInv, add_zero]
  exact (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p).left_inv (mem_extChartAt_source p)

/-- Translation by the actual boundary center preserves the model half-space. -/
theorem centeredExtChart_shift_mapsTo (p : M)
    (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    MapsTo (fun y : E ↦ extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p p + y)
      (range ((𝓡∂ 2).transContinuousLinearEquiv e))
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
  have hz := coordinate_zero_of_model_boundary e
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p p) hp
  intro y hy
  rw [ModelWithCorners.transContinuousLinearEquiv_range, e.image_eq_preimage_symm,
    mem_preimage, range_modelWithCornersEuclideanHalfSpace] at hy ⊢
  change 0 ≤ (e.symm (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p p + y)) 0
  simpa only [map_add, PiLp.add_apply, hz, zero_add] using (show 0 ≤ (e.symm y) 0 from hy)

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]

/-- The centered actual inverse chart has identity within derivative. -/
theorem centeredExtChartInv_hasMFDerivWithinAt_id
    (p : M) (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    HasMFDerivWithinAt 𝓘(ℝ, E) ((𝓡∂ 2).transContinuousLinearEquiv e)
      (centeredExtChartInv e p) (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0
      (ContinuousLinearMap.id ℝ (E)) := by
  let c : E := extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p p
  let shift : E → E := fun y ↦ c + y
  have hshiftF : HasFDerivWithinAt shift
      (ContinuousLinearMap.id ℝ (E)) (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0 := by
    simpa [shift, c] using
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add c).hasFDerivWithinAt
  have hshift := hshiftF.hasMFDerivWithinAt
  have hinv : HasMFDerivWithinAt 𝓘(ℝ, E) ((𝓡∂ 2).transContinuousLinearEquiv e)
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p).symm (range ((𝓡∂ 2).transContinuousLinearEquiv e)) c
      (ContinuousLinearMap.id ℝ _) := by
    have hd := (mdifferentiableWithinAt_extChartAt_symm
      (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (x := p) (mem_extChartAt_target p)).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm] at hd
    simpa [c] using hd
  have hmaps : (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ shift ⁻¹' range ((𝓡∂ 2).transContinuousLinearEquiv e) := by
    intro y hy
    exact centeredExtChart_shift_mapsTo e p hp hy
  have hinv0 : HasMFDerivWithinAt 𝓘(ℝ, E) ((𝓡∂ 2).transContinuousLinearEquiv e)
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) p).symm (range ((𝓡∂ 2).transContinuousLinearEquiv e)) (shift 0)
      (ContinuousLinearMap.id ℝ _) := by
    rw [show shift 0 = c by simp [shift]]
    exact hinv
  have hcomp := HasMFDerivWithinAt.comp 0 hinv0 hshift hmaps
  simpa [centeredExtChartInv, shift, c] using! hcomp

/-- The derivative of the actual immersion in the centred extended chart is its intrinsic
ambient differential. -/
theorem immersion_centeredExtChartInv_hasFDerivWithinAt
    (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) (p : M)
    (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv e p)
      (ambientDifferential F p) (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0 := by
  have hinv := centeredExtChartInv_hasMFDerivWithinAt_id e p hp
  have hF : HasMFDerivAt ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, (AmbientN n)) F.toFun p
      (mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, (AmbientN n)) F.toFun p) :=
    (F.contMDiff_two.mdifferentiableAt (by norm_num)).hasMFDerivAt
  have hF0 : HasMFDerivAt ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, (AmbientN n)) F.toFun
      (centeredExtChartInv e p 0)
      (mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, (AmbientN n)) F.toFun p) := by
    rw [centeredExtChartInv_zero]
    exact hF
  have hmaps : (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆
      (centeredExtChartInv e p) ⁻¹' (Set.univ : Set M) := by
    intro y hy
    trivial
  have hcomp := HasMFDerivWithinAt.comp 0 hF0.hasMFDerivWithinAt hinv hmaps
  simpa [ambientDifferential] using! hcomp.hasFDerivWithinAt


/-- Nonnegative rays in the model stay on the interior side of its boundary. -/
theorem nonnegative_ray_mem_model {v : E}
    (hv : v ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e))
    {t : ℝ} (ht : 0 ≤ t) :
    t • v ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) := by
  rw [ModelWithCorners.transContinuousLinearEquiv_range, e.image_eq_preimage_symm,
    mem_preimage, range_modelWithCornersEuclideanHalfSpace] at hv ⊢
  change 0 ≤ (e.symm (t • v)) 0
  simpa only [map_smul, PiLp.smul_apply, smul_eq_mul] using
    mul_nonneg ht (show 0 ≤ (e.symm v) 0 from hv)

/-- The actual chart ray has its prescribed immersed one-sided derivative. -/
theorem immersion_ray_hasDerivWithinAt
    (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) (p : M)
    (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p)
    (v : E) (hv : v ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e)) :
    HasDerivWithinAt (fun t : ℝ ↦ F.toFun (centeredExtChartInv e p (t • v)))
      (ambientDifferential F p v) (Ici 0) 0 := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ t • v) v (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt
  have hd := immersion_centeredExtChartInv_hasFDerivWithinAt e F p hp
  have hd0 : HasFDerivWithinAt (F.toFun ∘ centeredExtChartInv e p)
      (ambientDifferential F p) (range ((𝓡∂ 2).transContinuousLinearEquiv e))
      ((0 : ℝ) • v) := by simpa using hd
  have hc := hd0.comp_hasDerivWithinAt 0 hline
    (fun t ht ↦ nonnegative_ray_mem_model e hv ht)
  simpa only [Function.comp_def] using! hc

/-- An exterior local minimum on the actual chart restricts to each inward ray. -/
theorem immersion_ray_exterior_domain
    (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) (p : M)
    (v : E) (hv : v ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hext : IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2)
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0) :
    IsLocalMinOn (fun t : ℝ ↦ ‖F.toFun (centeredExtChartInv e p (t • v))‖ ^ 2)
      (Ici 0) 0 := by
  have hlocal : IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2)
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ((0 : ℝ) • v) := by
    simpa using hext
  exact hlocal.comp_continuousOn
    (g := fun t : ℝ ↦ t • v)
    (fun t ht ↦ nonnegative_ray_mem_model e hv ht)
    (continuous_id.smul continuous_const).continuousOn (by simp)

end SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv_zero

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChart_shift_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChart_shift_mapsTo

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv_hasMFDerivWithinAt_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.centeredExtChartInv_hasMFDerivWithinAt_id

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_centeredExtChartInv_hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_centeredExtChartInv_hasFDerivWithinAt

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.nonnegative_ray_mem_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.nonnegative_ray_mem_model

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_ray_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_ray_hasDerivWithinAt

/-- info: 'SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_ray_exterior_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry.immersion_ray_exterior_domain
