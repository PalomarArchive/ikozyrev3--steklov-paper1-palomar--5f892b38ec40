module

public import SteklovLean.RiemannianBoundaryExtendedEquation
public import SteklovLean.ConformalPhysicalConormalDecomposition

@[expose] public section

/-! # Full-ball elliptic equations for physical Cauchy zero extensions

The continued coefficient is constructed, positive definite and C2, and
agrees with the original metric flux. The actual mode combination extended
by zero solves its equation at every point of the full ball.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalBoundaryEllipticEquation

open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
open ConformalSmoothNormalTrace ConformalSmoothHarmonicSpace
open ConformalDirichletModelTransport FinitePunctureConformalHarmonicity
open ConformalPhysicalConormalDecomposition ConformalVariableOrderAsymptoticData

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The area-weighted inverse metric in actual planar chart coordinates,
with the original metric supplied explicitly. -/
def coefficientMatrixOf
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    [IsManifold I ∞ M]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace I q)) (c : M) (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  RiemannianChartFlux.fluxMatrix I (halfSpaceBasis e) c
    ((extChartAt I c).symm (fromPair e z))

/-- Construct the positive-definite coefficient continuation and the full-ball
equation from actual explicit-metric harmonicity and physical Cauchy data. -/
theorem exists_extended_equation
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    [IsManifold I ∞ M]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace I q))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianCoordinateLaplacian.intrinsicLaplacianOf I
      { g with contMDiff := g.contMDiff.of_le (by simp) } f q = 0)
    (hzero : ∀ q ∈ I.boundary M, f q = 0)
    (hnormal : ∀ q ∈ I.boundary M, normalDerivativeRaw I e g f q = 0)
    (c : M) (hc : c ∈ I.boundary M) :
    ∃ r > 0, ∃ w : Plane → ℝ, ∃ A : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ i j, ContDiffOn ℝ 2 (fun z ↦ A z i j) (Metric.ball ((fromPair e).symm (extChartAt I c c)) r)) ∧
      (∀ z ∈ Metric.ball ((fromPair e).symm (extChartAt I c c)) r, (A z).PosDef) ∧
      EqOn A (coefficientMatrixOf I e g c) (positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      EqOn (PlanarZeroExtensionEquation.divergence A w) 0 (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r,
        fromPair e z ∈ (extChartAt I c).target) ∧
      EqOn w (fun z ↦ f ((extChartAt I c).symm (fromPair e z)))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  subst I
  letI : RiemannianBundle
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  apply RiemannianBoundaryExtendedEquation.exists_extended_equation e hf _ hzero hnormal c hc
  intro q
  exact (RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
    ((𝓡∂ 2).transContinuousLinearEquiv e)
    { g with contMDiff := g.contMDiff.of_le (by simp) } (hf.of_le (by simp)) q).trans (hlap q)

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- The actual harmonic carrier and vanishing physical Cauchy data construct
the full-ball elliptic equation; no coefficient extension is supplied. -/
theorem exists_extended_equation_of_harmonic
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (hzero : boundaryRestriction (𝓡∂ 2) u.1 = 0)
    (hnormal : normalDerivative g u.1 = 0)
    (c : M) (hc : c ∈ (𝓡∂ 2).boundary M) :
    let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ r > 0, ∃ w : Plane → ℝ, ∃ A : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ i j, ContDiffOn ℝ 2 (fun z ↦ A z i j) (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r)) ∧
      (∀ z ∈ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r, (A z).PosDef) ∧
      EqOn A (coefficientMatrixOf (𝓡∂ 2) e g c) (positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      EqOn (PlanarZeroExtensionEquation.divergence A w) 0 (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r,
        fromPair e z ∈ (extChartAt (𝓡∂ 2) c).target) ∧
      EqOn w (fun z ↦ u.1 ((extChartAt (𝓡∂ 2) c).symm (fromPair e z)))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  apply exists_extended_equation (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm
    g u.property.1 u.property.2 _ _ c hc
  · exact (boundaryRestriction_eq_zero_iff (𝓡∂ 2) u.1).mp hzero
  · intro q hq
    exact congrFun hnormal ⟨q, hq⟩

/-- A zero physical conormal relation constructs a full-ball elliptic
equation solved by the actual combination extended by zero. Interior UCP
for this variable-coefficient equation remains a separate obligation. -/
theorem exists_extended_equation_of_normalModes_eq_zero
    {J : Type*} [Fintype J] {order : J → ℕ} {R : J → ℝ}
    {p : J → OpenPartialHomeomorph M ℂ}
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (a : Coefficients J order) (ha : normalModes g D a = 0)
    (c : M) (hc : c ∈ (𝓡∂ 2).boundary M) :
    let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ r > 0, ∃ w : Plane → ℝ, ∃ A : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ i j, ContDiffOn ℝ 2 (fun z ↦ A z i j) (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r)) ∧
      (∀ z ∈ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r, (A z).PosDef) ∧
      EqOn A (coefficientMatrixOf (𝓡∂ 2) e g c) (positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      EqOn (PlanarZeroExtensionEquation.divergence A w) 0 (Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r,
        fromPair e z ∈ (extChartAt (𝓡∂ 2) c).target) ∧
      EqOn w (fun z ↦ D.raw a ((extChartAt (𝓡∂ 2) c).symm (fromPair e z)))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt (𝓡∂ 2) c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  exact exists_extended_equation_of_harmonic g ⟨D.raw a, D.raw_mem_smoothHarmonic a⟩
    (D.raw_trace a) (congrArg Subtype.val ha) c hc

end SteklovLean.ConformalBoundaryEllipticEquation

/-- info: 'SteklovLean.ConformalBoundaryEllipticEquation.exists_extended_equation_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryEllipticEquation.exists_extended_equation_of_harmonic

/-- info: 'SteklovLean.ConformalBoundaryEllipticEquation.exists_extended_equation_of_normalModes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryEllipticEquation.exists_extended_equation_of_normalModes_eq_zero
