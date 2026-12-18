module

public import SteklovLean.OriginalInteriorEnergyEstimate
public import SteklovLean.OriginalPairLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.OriginalRawFirstL2
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)



/-- The unlocalized original covector readings are L2 on every compact
pair-chart region, directly from the original weak differential. -/
theorem on_compact (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) (i : Fin 2) :
    MemLp (OriginalInteriorEnergyEstimate.raw_first I b c G i) 2 (volume.restrict C) := by
  apply OriginalPairLocalL2.transport μ (BasisPairJacobian.toPair b) hC
  have hK := hC.image (BasisPairJacobian.toPair b).symm.continuous
  have hKU : (BasisPairJacobian.toPair b).symm '' C ⊆ ClosableManifold.chartU I c := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := hCU hy
    simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx
  exact ((hG c i).2 _ hK hKU).2

end SteklovLean.OriginalRawFirstL2

/-- info: 'SteklovLean.OriginalRawFirstL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRawFirstL2.on_compact
