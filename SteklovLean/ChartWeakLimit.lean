module

public import SteklovLean.LocalL2Congruence
public import SteklovLean.ClassicalChartWeakDerivative
public import SteklovLean.CompactChartL2Transport
public import SteklovLean.WeakFirstChartSemantics

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ChartWeakLimit
open ClosableManifold WeakDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Limits of genuine C2 chart scalars and their actual within-derivatives
satisfy the local weak identity. The conversion uses only the open chart interior. -/
theorem on_chart (c : M) (i : Fin 2) {f : ℕ → M → ℝ} {f₀ : M → ℝ} {g : E → ℝ}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 2 (f n))
    (hmem : ∀ K : Set E, IsCompact K → K ⊆ chartU I c →
      MemLp (chartRep I c f₀) 2 (μ.restrict K) ∧ MemLp g 2 (μ.restrict K))
    (hs : WeakDerivativeLimits.TendstoLocallyL2 μ (chartU I c)
      (fun n ↦ chartRep I c (f n)) (chartRep I c f₀))
    (hd : WeakDerivativeLimits.TendstoLocallyL2 μ (chartU I c)
      (fun n y ↦ fderivWithin ℝ (f n ∘ (extChartAt I c).symm) (range I) y (b i)) g) :
    HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c f₀) g (b i) (chartU I c) := by
  have he (n : ℕ) (y : E) (hy : y ∈ chartU I c) :
      fderivWithin ℝ (f n ∘ (extChartAt I c).symm) (range I) y (b i) =
        fderiv ℝ (chartRep I c (f n)) y (b i) := by
    rw [fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy),
      fderiv_chartRep I c (f n) hy]
  exact WeakDerivativeLimits.weakLine_of_tendstoLocallyL2 μ
    (fun n ↦ ClassicalChartWeakDerivative.of_contMDiff I μ b c i (hf n)) hmem hs
    (LocalL2Congruence.tendsto_on μ he (fun _ _ ↦ rfl) hd)

end SteklovLean.ChartWeakLimit

/-- info: 'SteklovLean.ChartWeakLimit.on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartWeakLimit.on_chart
