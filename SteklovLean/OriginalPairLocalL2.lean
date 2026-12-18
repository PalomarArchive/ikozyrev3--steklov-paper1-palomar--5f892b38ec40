module

public import SteklovLean.OriginalCoordinateLoadL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalPairLocalL2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Local L2 membership transports to an arbitrary compact in the pair plane
through the actual linear equivalence and Haar scaling, without a cutoff in the result. -/
theorem transport (L : E ≃L[ℝ] (ℝ × ℝ)) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    {f : E → ℝ} (hf : MemLp f 2 (μ.restrict (L.symm '' C))) :
    MemLp (fun y ↦ f (L.symm y)) 2 (volume.restrict C) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have hK := hC.image L.symm.continuous
  have hh := CompactAffineL2Convergence.raw_on μ volume L 0 hK (fun _ ↦ 1) continuous_const
    hC.measurableSet (fun y hy _ ↦ by
      simpa only [AffineHaarWeakTransport.affine_symm_apply, sub_zero] using mem_image_of_mem L.symm hy)
    (fun _ : ℕ ↦ hf) hf (by simp)
  simpa only [AffineHaarWeakTransport.affine_symm_apply, sub_zero, one_mul] using hh.1

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (F : ImmersionCoordinates.C2Immersion (M := M) I)

/-- Every actual coordinate flux component is L2 on every compact subset of
the pair chart. This is the uncut coefficient required by local weak test extension. -/
theorem flux {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (c : M) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) (i : Fin 2) :
    MemLp (fun y ↦ OriginalWeakFluxL2.flux b F c G i ((BasisPairJacobian.toPair b).symm y))
      2 (volume.restrict C) := by
  apply transport μ (BasisPairJacobian.toPair b) hC
  apply OriginalWeakFluxL2.on_compact μ b F hG c (hC.image (BasisPairJacobian.toPair b).symm.continuous) _ i
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨x, hx, he⟩ := hCU hy
  simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx

/-- The actual area-weighted compact physical source is locally L2 in pair
coordinates, with its literal load indicator and no additional cutoff. -/
theorem source {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    MemLp (fun y ↦ ImmersionChartFlux.area F b c
        ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) *
      (S.indicator ρ) ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)))
      2 (volume.restrict C) := by
  apply transport μ (BasisPairJacobian.toPair b) hC
    (f := fun z ↦ ImmersionChartFlux.area F b c ((extChartAt I c).symm z) *
      (S.indicator ρ) ((extChartAt I c).symm z))
  apply OriginalCoordinateLoadL2.on_compact μ b F hS hρ c
    (hC.image (BasisPairJacobian.toPair b).symm.continuous)
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨x, hx, he⟩ := hCU hy
  apply ChartBridge.chartU_subset_target'' I c
  simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx

end SteklovLean.OriginalPairLocalL2

/-- info: 'SteklovLean.OriginalPairLocalL2.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalPairLocalL2.transport

/-- info: 'SteklovLean.OriginalPairLocalL2.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalPairLocalL2.flux

/-- info: 'SteklovLean.OriginalPairLocalL2.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalPairLocalL2.source
