module

public import SteklovLean.CovectorEvaluationLimit
public import SteklovLean.CompactChartConvergence

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ClassicalDifferentialChartLimit
open RiemannianGradient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Actual chart-frame evaluations converge on a compact physical chart piece.
Frame boundedness and measurability of the original test components are derived. -/
theorem on_compact (c : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (i : ι) {S : Set M} (hS : IsCompact S)
    (hSc : S ⊆ (chartAt H c).source) (u : ℕ → M → ℝ) (hreg : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 2 (u n))
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (u n) x - G x‖) 2 μ)
    {a : ℕ → ℕ}
    (ha : ∀ᵐ x ∂μ, Tendsto (fun k ↦ mvfderiv I (u (a k)) x) atTop (𝓝 (G x)))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (u n) x - G x‖) 2 μ).toReal)
      atTop (𝓝 0)) :
    let v := frame (trivializationAt E (TangentSpace I (M := M)) c) b i
    MemLp (fun x ↦ G x (v x)) 2 (μ.restrict S) ∧
      (∀ n, MemLp (fun x ↦ mvfderiv I (u n) x (v x) - G x (v x)) 2 (μ.restrict S)) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ mvfderiv I (u n) x (v x) - G x (v x))
        2 (μ.restrict S)).toReal) atTop (𝓝 0) := by
  intro v
  obtain ⟨C, hC, hb⟩ := ClosableManifold.exists_bound_norm_frame I c b i hS hSc
  have hv : ∀ᵐ x ∂μ.restrict S, ‖v x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hb x hx
  have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦ mvfderiv I (u n) x (v x)) (μ.restrict S) := by
    have hc := ClosableManifold.continuousOn_component_manifold I c b i
      (ContGrad.hasContGrad_of_contMDiff I ((hreg n).of_le (by norm_num)))
    exact (hc.mono hSc).aestronglyMeasurable hS.measurableSet
  have hlocal : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (u n) x - G x‖)
      2 (μ.restrict S)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ ht
    intro n
    exact ENNReal.toReal_mono (hd n).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  exact CovectorEvaluationLimit.tendsto (μ.restrict S)
    (fun n x ↦ mvfderiv I (u n) x) G v hC hv hm
    (hG.restrict S) (fun n ↦ (hd n).restrict S) (ae_restrict_of_ae ha) hlocal

end SteklovLean.ClassicalDifferentialChartLimit

/-- info: 'SteklovLean.ClassicalDifferentialChartLimit.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalDifferentialChartLimit.on_compact
