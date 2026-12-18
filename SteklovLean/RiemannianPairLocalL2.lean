module

public import SteklovLean.OriginalPairLocalL2
public import SteklovLean.RiemannianCoordinateLoadL2
public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.OriginalRawFirstL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianPairLocalL2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Every intrinsic coordinate flux component is `L²` on each compact subset
of the pair chart. -/
theorem flux {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (c : M) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c)
    (i : Fin 2) :
    MemLp (fun y ↦ RiemannianWeakFluxL2.flux I b c G i
      ((BasisPairJacobian.toPair b).symm y)) 2 (volume.restrict C) := by
  apply OriginalPairLocalL2.transport μ (BasisPairJacobian.toPair b) hC
  apply RiemannianWeakFluxL2.on_compact I μ b c G
    (hC.image (BasisPairJacobian.toPair b).symm.continuous)
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := hCU hy
    apply ChartBridge.chartU_subset_target'' I c
    simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx
  · intro j
    have hK := hC.image (BasisPairJacobian.toPair b).symm.continuous
    have hKU : (BasisPairJacobian.toPair b).symm '' C ⊆
        ClosableManifold.chartU I c := by
      rintro z ⟨y, hy, rfl⟩
      obtain ⟨x, hx, he⟩ := hCU hy
      simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx
    exact ((hG c j).2 _ hK hKU).2

/-- The intrinsic area-weighted compact physical source is locally `L²` in
pair coordinates with its literal load indicator. -/
theorem source {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    MemLp (fun y ↦ RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) *
      (S.indicator ρ) ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)))
      2 (volume.restrict C) := by
  apply OriginalPairLocalL2.transport μ (BasisPairJacobian.toPair b) hC
    (f := fun z ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm z) *
      (S.indicator ρ) ((extChartAt I c).symm z))
  apply RiemannianCoordinateLoadL2.on_compact I μ b hS hρ c
    (hC.image (BasisPairJacobian.toPair b).symm.continuous)
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨x, hx, he⟩ := hCU hy
  apply ChartBridge.chartU_subset_target'' I c
  simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx

end SteklovLean.RiemannianPairLocalL2

/-- info: 'SteklovLean.RiemannianPairLocalL2.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalL2.flux

/-- info: 'SteklovLean.RiemannianPairLocalL2.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalL2.source
