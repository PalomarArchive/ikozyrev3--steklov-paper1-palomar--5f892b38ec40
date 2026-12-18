module

public import SteklovLean.HigherCodimensionImmersionMinimalCoordinates
public import SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry
public import SteklovLean.HigherCodimensionFullChartInwardConormalCurve

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Linear ambient coordinates on an exterior free-boundary minimal surface

This packages the two conclusions of `lem:coord_harmonic` for the actual
immersed surface.  Minimality makes every linear ambient coordinate harmonic,
and the exterior free-boundary geometry gives its outward conormal derivative
with the sign `-1`.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionConformalCoordinateHarmonic

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric HigherCodimensionImmersionLeviCivita
open HigherCodimensionImmersionMinimalCoordinates HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The ambient linear functional `x ↦ <a,x>`, in the standard coordinate
basis of Euclidean n-space. -/
def ambientLinearFunctional (a : (AmbientN n)) : (AmbientN n) →L[ℝ] ℝ :=
  ∑ i : Fin n, a i • ambientCoordinate i

@[simp] theorem ambientLinearFunctional_apply (a x : (AmbientN n)) :
    ambientLinearFunctional a x = inner ℝ a x := by
  simp [ambientLinearFunctional, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

/-- The paper's linear coordinate `ell_a = <a,F>`. -/
def linearCoordinate (F : C2Immersion n (M := M) I) (a : (AmbientN n)) : M → ℝ :=
  ambientLinearFunctional a ∘ F.toFun

@[simp] theorem linearCoordinate_apply
    (F : C2Immersion n (M := M) I) (a : (AmbientN n)) (p : M) :
    linearCoordinate F a p = inner ℝ a (F.toFun p) := by
  simp [linearCoordinate]

theorem linearCoordinate_eq_sum
    (F : C2Immersion n (M := M) I) (a : (AmbientN n)) :
    linearCoordinate F a = ∑ i : Fin n, a i • F.immersionCoordinate i := by
  funext p
  simp [linearCoordinate, ambientLinearFunctional, Finset.sum_apply]

/-- Every linear ambient coordinate of a `C²` immersion is `C²`. -/
theorem linearCoordinate_contMDiff_two
    (F : C2Immersion n (M := M) I) (a : (AmbientN n)) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (linearCoordinate F a) :=
  (ambientLinearFunctional a).contMDiff.comp F.contMDiff_two

/-- Minimality gives `Delta_g ell_a = 0` for every ambient direction `a`. -/
theorem laplacian_linearCoordinate_eq_zero_of_minimal
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) (a : (AmbientN n)) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    CovariantHessian.laplacian I (inducedLeviConnection F)
      (linearCoordinate F a) p = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  rw [linearCoordinate_eq_sum]
  classical
  have hterm (i : Fin n) : ContMDiff I 𝓘(ℝ, ℝ) 2
      (a i • F.immersionCoordinate i) := by
    change ContMDiff I 𝓘(ℝ, ℝ) 2
      (fun x ↦ a i * F.immersionCoordinate i x)
    exact contMDiff_const.mul (F.immersionCoordinate_contMDiff_two i)
  have hsum (s : Finset (Fin n)) : ContMDiff I 𝓘(ℝ, ℝ) 2
      (∑ j ∈ s, a j • F.immersionCoordinate j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contMDiff_zero : ContMDiff I 𝓘(ℝ, ℝ) 2 (0 : M → ℝ))
    | @insert j t hj iht =>
        rw [Finset.sum_insert hj]
        exact (hterm j).add iht
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => exact CovariantHessian.laplacian_zero I (inducedLeviConnection F) p
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hiSmooth : ContMDiff I 𝓘(ℝ, ℝ) 2
          (a i • F.immersionCoordinate i) := by
        exact hterm i
      have hsSmooth : ContMDiff I 𝓘(ℝ, ℝ) 2
          (∑ j ∈ s, a j • F.immersionCoordinate j) := by
        exact hsum s
      rw [CovariantHessian.laplacian_add I (inducedLeviConnection F)
        (ContGrad.hasDiffGrad_of_contMDiff_two I hiSmooth)
        (ContGrad.hasDiffGrad_of_contMDiff_two I hsSmooth) p]
      rw [CovariantHessian.laplacian_smul I (inducedLeviConnection F) (a i)
        (ContGrad.hasDiffGrad_of_contMDiff_two I
          (F.immersionCoordinate_contMDiff_two i)) p]
      rw [all_coordinateLaplacians_eq_zero_of_minimal F hE hminimal i p, ih]
      simp

/-- The differential of `ell_a` is the ambient functional applied to the
differential of the immersion. -/
theorem mfderiv_linearCoordinate_apply
    (F : C2Immersion n (M := M) I) (a : (AmbientN n)) (p : M)
    (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) (linearCoordinate F a) p v =
      ambientLinearFunctional a (ambientDifferential F p v) := by
  have ha : MDifferentiableAt 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, ℝ)
      (ambientLinearFunctional a : (AmbientN n) → ℝ) (F.toFun p) :=
    (ambientLinearFunctional a).differentiableAt.mdifferentiableAt
  have hF : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) F.toFun p :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  rw [linearCoordinate, mfderiv_comp p ha hF, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- At an exterior free boundary, every linear coordinate has outward
conormal derivative `-ell_a`. -/
theorem conormal_linearCoordinate_eq_neg
    (F : C2Immersion n (M := M) I) (p : M)
    (G : IntrinsicExteriorFreeBoundaryPointData F p) (a : (AmbientN n)) :
    mfderiv I 𝓘(ℝ, ℝ) (linearCoordinate F a) p G.outwardConormal =
      -linearCoordinate F a p := by
  rw [mfderiv_linearCoordinate_apply]
  rw [G.ambientDifferential_outwardConormal_eq_neg_position]
  simp [linearCoordinate]
  rfl

/-- Paper-facing form of `lem:coord_harmonic`: for a minimal immersed surface
whose boundary points carry the source-shaped exterior free-boundary geometry,
every `ell_a = <a,F>` is harmonic and satisfies `partial_nu ell_a = -ell_a`
on the whole boundary. -/
theorem linearCoordinate_harmonic_and_freeBoundary
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    (hfree : ∀ p, p ∈ I.boundary M →
      IntrinsicExteriorFreeBoundaryPointData F p)
    (a : (AmbientN n)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    (∀ p : M, CovariantHessian.laplacian I (inducedLeviConnection F)
        (linearCoordinate F a) p = 0) ∧
      ∀ p (hp : p ∈ I.boundary M),
        mfderiv I 𝓘(ℝ, ℝ) (linearCoordinate F a) p
          (hfree p hp).outwardConormal =
            -linearCoordinate F a p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  constructor
  · intro p
    exact laplacian_linearCoordinate_eq_zero_of_minimal F hE hminimal a p
  · intro p hp
    exact conormal_linearCoordinate_eq_neg F p (hfree p hp) a

section FullChart

open Set
open FullChartAffineWeakJet HigherCodimensionImmersionChartConormal
open HigherCodimensionFullChartCenteredBoundaryGeometry HigherCodimensionFullChartInwardConormalCurve

variable (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- `lem:coord_harmonic` with the boundary hypotheses stated on genuine
manifold-with-boundary charts.  The conormal is the metric unit conormal
constructed from the induced metric; its exterior sign is derived from the
sphere orthogonality and the one-sided exterior condition. -/
theorem linearCoordinate_harmonic_and_exterior_fullChart
    (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    (hunit : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      ‖F.toFun p‖ = 1)
    (horth : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      ∀ w : (AmbientN n), (inner ℝ (F.toFun p) w : ℝ) = 0 →
        (inner ℝ (ambientDifferential F p
          (conormal F (halfSpaceBasis e) p p)) w : ℝ) = 0)
    (hext : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      IsLocalMinOn
        (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2)
        (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0)
    (a : (AmbientN n)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
      ⟨g.toRiemannianMetric⟩
    (∀ p : M, CovariantHessian.laplacian
        ((𝓡∂ 2).transContinuousLinearEquiv e)
        (inducedLeviConnection F) (linearCoordinate F a) p = 0) ∧
      ∀ p (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M),
        mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ)
          (linearCoordinate F a) p (conormal F (halfSpaceBasis e) p p) =
            -linearCoordinate F a p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  constructor
  · intro p
    exact laplacian_linearCoordinate_eq_zero_of_minimal F hE hminimal a p
  · intro p hp
    rw [mfderiv_linearCoordinate_apply]
    rw [(conormal_eq_neg_position_of_exterior e F p hp
      (hunit p hp) (horth p hp) (hext p hp)).1]
    simp [linearCoordinate]
    rfl

end FullChart

end SteklovLean.HigherCodimensionConformalCoordinateHarmonic

/-- info: 'SteklovLean.HigherCodimensionConformalCoordinateHarmonic.laplacian_linearCoordinate_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalCoordinateHarmonic.laplacian_linearCoordinate_eq_zero_of_minimal

/-- info: 'SteklovLean.HigherCodimensionConformalCoordinateHarmonic.conormal_linearCoordinate_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalCoordinateHarmonic.conormal_linearCoordinate_eq_neg

/-- info: 'SteklovLean.HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_freeBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_freeBoundary

/-- info: 'SteklovLean.HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_exterior_fullChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_exterior_fullChart
