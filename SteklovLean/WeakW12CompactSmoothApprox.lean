module

public import SteklovLean.WeakW12CompactDensity

@[expose] public section

/-! # Actual compact smooth approximation on whole physical compact regions
Finite sums of the constructed local smooth sequences converge in the original
weighted quadratic weak norm. No global density premise is used.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12CompactSmoothApprox
open WeakW12Carrier WeakW12Classical WeakW12Cutoff WeakW12CompactDensity
open FullChartAffineWeakJet FullChartCompactPartition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hrho hpos

/-- A weak piece fixed by its geometric localizer has an actual globally
smooth classical sequence with one compact support and the original weak limit. -/
theorem exists_patch_approx
    (P : Patch (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    (hu : cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      P.smooth P.compact hrho hpos (SeparationQuotient.mk u) = SeparationQuotient.mk u) :
    ∃ T : Set M, IsCompact T ∧
      ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        tsupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ⊆ T) ∧
      Tendsto (fun n ↦ toWeak _ μ (halfSpaceBasis e) (s n)) atTop (𝓝 (SeparationQuotient.mk u)) := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  obtain ⟨T, _, hT, _, hseq⟩ := WeakW12LocalSmoothApprox.exists_approx e μ P.centre hrho hpos
    P.compact_buffer P.buffer_subset P.cutoff P.smooth_cutoff P.support_range
    0 (zero_mem_model_boundary e) P.support_interior
  obtain ⟨s, hs, hn⟩ := hseq u
  refine ⟨T, hT, s, fun n ↦ (hs n).2, ?_⟩
  rw [← hu]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw I μ (halfSpaceBasis e) (s n)) -
    SeparationQuotient.mk (WeakW12SmoothLiftLimit.cutoffRaw e μ P.centre hrho hpos
      P.compact_buffer P.buffer_subset P.cutoff P.smooth_cutoff P.support_range u)‖) atTop (𝓝 0)
  simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hn

/-- Every full weak scalar supported on a whole physical compact has a
sequence of globally smooth original C1dT functions, with one compact support,
converging in the original physical weighted quadratic norm. -/
theorem exists_approx
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    {S : Set M} (hS : IsCompact S)
    (hs : ∀ p, p ∉ S → (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 p = 0) :
    ∃ T : Set M, IsCompact T ∧
      ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        tsupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ⊆ T) ∧
      Tendsto (fun n ↦ ‖toWeakRaw _ μ (halfSpaceBasis e) (s n) - u‖) atTop (𝓝 0) := by
  classical
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  obtain ⟨N, P, v, hv, hsum⟩ := exists_patch_decomposition e μ hrho hpos u hS hs
  choose T hT s hsc hlim using fun i : Fin N ↦ exists_patch_approx e μ hrho hpos (P i) (v i) (hv i)
  let t := fun n ↦ ∑ i, s i n
  have hfn (a : Finset (Fin N)) (n : ℕ) :
      MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (∑ i ∈ a, s i n) =
        ∑ i ∈ a, MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s i n) := by
    induction a using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, MS.C1dT.fn_zero]
    | @insert i a hi ih => simp only [Finset.sum_insert hi, MS.C1dT.fn_add, ih]
  have hU : IsCompact (⋃ i, T i) := isCompact_iUnion hT
  refine ⟨⋃ i, T i, hU, t, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · change ContMDiff I 𝓘(ℝ, ℝ) ∞ (MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (t n))
    rw [hfn]
    exact contMDiff_finsetSum' (fun i _ ↦ (hsc i n).1)
  · apply closure_minimal _ hU.isClosed
    intro p hp
    by_contra hn
    have hz : ∀ i, MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s i n) p = 0 := by
      intro i
      apply image_eq_zero_of_notMem_tsupport
      exact fun h ↦ hn (mem_iUnion.mpr ⟨i, (hsc i n).2 h⟩)
    apply hp
    change MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (t n) p = 0
    rw [hfn, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ ↦ hz i)
  · have ht : Tendsto (fun n ↦ toWeak I μ (halfSpaceBasis e) (t n)) atTop
        (𝓝 (SeparationQuotient.mk u)) := by
      have h := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
      rw [hsum] at h
      simpa only [t, map_sum] using h
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
    change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw I μ (halfSpaceBasis e) (t n)) -
      SeparationQuotient.mk u‖) atTop (𝓝 0) at hn
    simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hn

/-- Any original compact smooth cutoff of any full weak input admits the
constructed global smooth approximation, with no single-chart restriction. -/
theorem exists_cutoff_approx {χ : M → ℝ}
    (hχ : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ)
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ∃ T : Set M, IsCompact T ∧
      ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        tsupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ⊆ T) ∧
      Tendsto (fun n ↦ ‖toWeakRaw _ μ (halfSpaceBasis e) (s n) -
        cutoffRaw _ μ (halfSpaceBasis e) hχ hχc hrho hpos u‖) atTop (𝓝 0) := by
  apply exists_approx e μ hrho hpos _ hχc
  intro p hp
  change χ p * _ = 0
  rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

end SteklovLean.WeakW12CompactSmoothApprox

/-- info: 'SteklovLean.WeakW12CompactSmoothApprox.exists_patch_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactSmoothApprox.exists_patch_approx

/-- info: 'SteklovLean.WeakW12CompactSmoothApprox.exists_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactSmoothApprox.exists_approx

/-- info: 'SteklovLean.WeakW12CompactSmoothApprox.exists_cutoff_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactSmoothApprox.exists_cutoff_approx
