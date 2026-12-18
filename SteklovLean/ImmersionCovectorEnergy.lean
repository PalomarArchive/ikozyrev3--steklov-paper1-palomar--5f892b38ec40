module

public import SteklovLean.ContGrad
public import SteklovLean.ImmersionFluxHessianTrace
public import SteklovLean.ChartDirectionalDerivative

@[expose] public section

/-! # The original inverse-metric energy is intrinsic covector evaluation
The actual Gram inverse reads the existing Riesz gradient. This identifies
coordinate energy with an already defined invariant physical object.
-/
noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionCovectorEnergy
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartFlux
open ImmersionChartConormal ChartDirectionalDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The actual inverse Gram matrix is symmetric, also as an algebraic matrix. -/
theorem inverse_gram_symm (c p : M) (i j : Fin 2) :
    (gram F b c p)⁻¹ i j = (gram F b c p)⁻¹ j i := by
  have hs : (gram F b c p).IsSymm := by
    ext i j
    exact metricCoeff_symm F b c p j i
  exact (hs.inv.apply i j).symm

/-- Every original cotangent evaluates the existing Riesz gradient by the
same inverse-metric contraction as the weak energy in a valid chart. -/
theorem covector_grad_eq (c p : M) (hp : p ∈ (chartAt H c).source) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (α : TangentSpace I p →L[ℝ] ℝ) (f : M → ℝ),
      α (ContGrad.grad I f p) =
        ∑ i, ∑ j, (gram F b c p)⁻¹ i j * α (chartFrameFib I c p (b j)) * D I b c i f p := by
  intro g instMetric instContinuous α f
  have hpbase : p ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  rw [ContGrad.grad_eq_frame_sum_inverse_gramOp_mvfderiv I
    (trivializationAt E (TangentSpace I) c) b hpbase,
    ImmersionFluxHessianTrace.inverse_gramOp_apply F b c p hp]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inverse_gram_symm F b c p j i]
  simp only [D, RiemannianGradient.frame, chartFrameFib, chartFrame_eq_symmL I hp, axis]
  ring_nf
  rfl

end SteklovLean.ImmersionCovectorEnergy

/-- info: 'SteklovLean.ImmersionCovectorEnergy.inverse_gram_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionCovectorEnergy.inverse_gram_symm

/-- info: 'SteklovLean.ImmersionCovectorEnergy.covector_grad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionCovectorEnergy.covector_grad_eq
