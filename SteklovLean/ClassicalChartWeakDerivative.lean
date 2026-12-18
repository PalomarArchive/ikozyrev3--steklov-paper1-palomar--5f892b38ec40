module

public import SteklovLean.CompactChartL2Transport
public import SteklovLean.WeakFirstChartSemantics

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ClassicalChartWeakDerivative
open ClosableManifold WeakDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Actual C2 scalar functions satisfy the local weak first derivative identity
in every interior chart, with both slots locally in Haar L2. -/
theorem of_contMDiff (c : M) (i : Fin 2) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c f)
      (fun y ↦ fderiv ℝ (chartRep I c f) y (b i)) (b i) (chartU I c) := by
  have hd := hf.mdifferentiable (by norm_num)
  have hc := continuousOn_chartRep I c hd
  have hdc := continuousOn_fderiv_chartRep I c b i
    (ContGrad.hasContGrad_of_contMDiff I (hf.of_le (by norm_num)))
  refine ⟨?_, ?_⟩
  · intro φ hφ hs hU
    have h := EuclideanClosable.integral_fderiv_mul_test (μ := μ) (b i) (isOpen_chartU I c)
      (fun y hy ↦ differentiableAt_chartRep I c hd hy) hc hdc hφ hs hU
    linarith
  · intro K hK hKU
    have hm {g : E → ℝ} (hg : ContinuousOn g (chartU I c)) : MemLp g 2 (μ.restrict K) :=
      (memLp_two_iff_integrable_sq_norm ((hg.mono hKU).aestronglyMeasurable hK.measurableSet)).2
        (((hg.norm.pow 2).mono hKU).integrableOn_compact hK)
    exact ⟨hm hc, hm hdc⟩

/-- The genuine classical differential satisfies the full chartwise weak contract. -/
theorem hasWeakDifferential {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    WeakFirstChartSemantics.HasWeakDifferential I μ b f (mvfderiv I f) := by
  intro c i
  apply (of_contMDiff I μ b c i hf).congr_on (fun _ _ ↦ rfl)
  intro y hy
  have hp := (extChartAt I c).map_target (chartU_subset_target I c hy)
  change compRep I c b i f y = _
  rw [compRep_eq I c b i (hf.mdifferentiable (by norm_num)) hy]
  unfold InvariantFieldChartLimits.gradientFieldChartReading
  rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c _ hp i]

end SteklovLean.ClassicalChartWeakDerivative

/-- info: 'SteklovLean.ClassicalChartWeakDerivative.of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalChartWeakDerivative.of_contMDiff

/-- info: 'SteklovLean.ClassicalChartWeakDerivative.hasWeakDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalChartWeakDerivative.hasWeakDifferential
