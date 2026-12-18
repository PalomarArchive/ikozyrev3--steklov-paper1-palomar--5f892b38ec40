module

public import SteklovLean.RiemannianBoundaryZeroExtension
public import SteklovLean.PlanarEllipticCoefficientExtension
public import SteklovLean.PlanarZeroExtensionEquation

@[expose] public section

/-! # The actual Cauchy zero extension solves an elliptic equation on a full ball

The coefficient continuation is constructed from the original metric. It
retains the positive-side coefficient matrix and remains positive definite.
The same C2 scalar supplied by the geometric zero-extension theorem solves
its divergence equation on both sides and at the interface.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianBoundaryExtendedEquation

open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
open RiemannianBoundaryZeroExtension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContinuousRiemannianBundle E
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Construct the full-ball coefficient and equation for the physical
harmonic scalar with zero boundary Cauchy data. -/
theorem exists_extended_equation {f : M → ℝ}
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianSmoothChartFlux.laplacianField 𝓙 f q = 0)
    (hzero : ∀ q ∈ (𝓙).boundary M, f q = 0)
    (hnormal : ∀ q ∈ (𝓙).boundary M,
      mvfderiv 𝓙 f q (RiemannianChartConormal.conormal 𝓙 b q q) = 0)
    (c : M) (hc : c ∈ (𝓙).boundary M) :
    let p := (fromPair e).symm (extChartAt 𝓙 c c)
    ∃ r > 0, ∃ w : Plane → ℝ, ∃ A : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ 2 w (ball p r) ∧
      (∀ i j, ContDiffOn ℝ 2 (fun z ↦ A z i j) (ball p r)) ∧
      (∀ z ∈ ball p r, (A z).PosDef) ∧
      EqOn A (matrix e c) (positive ∩ ball p r) ∧
      EqOn (PlanarZeroExtensionEquation.divergence A w) 0 (ball p r) ∧
      (∀ z ∈ positive ∩ ball p r, fromPair e z ∈ (extChartAt 𝓙 c).target) ∧
      EqOn w (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ ball p r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  dsimp only
  let p := (fromPair e).symm (extChartAt 𝓙 c c)
  have hp : p.1 = 0 := by
    rw [normal_coordinate]
    exact coordinate_zero_of_model_boundary e (extChartAt 𝓙 c c) hc
  obtain ⟨R, hR, w, hw, ht, heq, hneg⟩ :=
    RiemannianBoundaryZeroExtension.exists_zero_extension e hf hlap hzero hnormal c hc
  have hmatrix (i j : Fin 2) : ContDiffOn ℝ 2
      (fun z ↦ matrix e c z i j) (HalfBallScalarExtension.halfBall p R) :=
    ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top 𝓙 b c i j).of_le
      (by simp)).comp (fromPair e).contDiff.contDiffOn ht
  have hsym (z : Plane) (_hz : z ∈ HalfBallScalarExtension.halfBall p R) :
      (matrix e c z).IsSymm := by
    ext i j
    exact RiemannianChartFlux.fluxCoeff_symm 𝓙 b c _ j i
  have hpos : (matrix e c p).PosDef := by
    have he : (extChartAt 𝓙 c).symm (fromPair e p) = c := by
      simp only [p, ContinuousLinearEquiv.apply_symm_apply,
        (extChartAt 𝓙 c).left_inv (mem_extChartAt_source c)]
    change (RiemannianChartFlux.fluxMatrix 𝓙 b c ((extChartAt 𝓙 c).symm (fromPair e p))).PosDef
    rw [he]
    exact RiemannianChartFlux.flux_posDef 𝓙 b c c (mem_chart_source _ c)
  obtain ⟨r, hr, hrR, A, hA, hAm, hAp⟩ :=
    PlanarEllipticCoefficientExtension.exists_extension hp hR hmatrix hsym hpos
  have hsub : ball p r ⊆ ball p R := ball_subset_ball hrR.le
  have ht' : ∀ z ∈ positive ∩ ball p r, fromPair e z ∈ (extChartAt 𝓙 c).target :=
    fun z hz ↦ ht z ⟨hz.1, hsub hz.2⟩
  have heq' : EqOn w (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ ball p r) :=
    fun z hz ↦ heq ⟨hz.1, hsub hz.2⟩
  have hw' : ContDiffOn ℝ 2 w (ball p r) := hw.mono hsub
  refine ⟨r, hr, w, A, hw', hA, hAp, hAm, ?_, ht', heq', hneg⟩
  apply PlanarZeroExtensionEquation.divergence_eq_zero_on_full isOpen_ball
    (fun i j ↦ (hA i j).of_le (by norm_num)) hw' _ (fun z _ hz ↦ hneg z hz)
  intro z hz hz0
  have hAgerm : A =ᶠ[𝓝 z] matrix e c := by
    filter_upwards [isOpen_ball.mem_nhds hz,
      (isOpen_lt continuous_const continuous_fst).mem_nhds hz0] with y hy hy0
    exact hAm ⟨hy0.le, hy⟩
  rw [PlanarZeroExtensionEquation.divergence_congr_coeff w hAgerm]
  exact RiemannianBoundaryZeroExtension.divergence_eq_zero e c hf hlap
    isOpen_ball hw' ht' heq' hz hz0

end SteklovLean.RiemannianBoundaryExtendedEquation

/-- info: 'SteklovLean.RiemannianBoundaryExtendedEquation.exists_extended_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryExtendedEquation.exists_extended_equation
