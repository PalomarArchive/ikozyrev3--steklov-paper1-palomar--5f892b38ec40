module

public import SteklovLean.FullChartCompactPartition
public import SteklovLean.WeakW12LocalSmoothApprox

@[expose] public section

/-! # Classical closure for every compactly supported full weak scalar
The finite partition covers the whole physical compact. Only scalar support
is required: uniqueness of the actual weak covector supplies quotient equality.
End-cutoff convergence and unrestricted global density remain separate.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12CompactDensity
open WeakW12Carrier WeakW12Classical WeakW12Cutoff WeakW12ScalarClasses
open FullChartAffineWeakJet FullChartCompactPartition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

/-- A fixed model boundary center is available even for an interior physical chart. -/
theorem zero_mem_model_boundary :
    (0 : E) ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
  have he : frontier (e '' range (𝓡∂ 2)) = e '' frontier (range (𝓡∂ 2)) :=
    (e.toHomeomorph.image_frontier _).symm
  rw [ModelWithCorners.transContinuousLinearEquiv_range, he,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨0, by simp, map_zero e⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hrho hpos

/-- Every geometric patch localizer sends the entire weak space into classical closure. -/
theorem patch_cutoff_mem_closure
    (P : Patch (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      P.smooth P.compact hrho hpos x ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) :=
  WeakW12LocalSmoothApprox.cutoff_mem_closure e μ P.centre hrho hpos
    P.compact_buffer P.buffer_subset P.cutoff P.smooth_cutoff P.support_range
    0 (zero_mem_model_boundary e) P.support_interior x

/-- A full weak scalar supported on a physical compact is a finite sum of
actual weak pieces, each fixed by its geometric chart localizer. -/
theorem exists_patch_decomposition
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    {S : Set M} (hS : IsCompact S)
    (hs : ∀ p, p ∉ S → (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 p = 0) :
    ∃ N : ℕ, ∃ P : Fin N → Patch (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e),
      ∃ v : Fin N → Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ i, cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (P i).smooth (P i).compact hrho hpos (SeparationQuotient.mk (v i)) =
          SeparationQuotient.mk (v i)) ∧
      (∑ i, SeparationQuotient.mk (v i)) = SeparationQuotient.mk u := by
  classical
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  obtain ⟨N, P, Q, hQ, hQc⟩ := exists_partition I hS
  let v := fun i : Fin N ↦ cutoffRaw I μ (halfSpaceBasis e) (Q i).contMDiff (hQc i) hrho hpos u
  refine ⟨N, P, v, fun i ↦ ?_, ?_⟩
  · show cutoff I μ (halfSpaceBasis e) (P i).smooth (P i).compact hrho hpos
        (SeparationQuotient.mk (v i)) = SeparationQuotient.mk (v i)
    rw [cutoff_mk]
    apply (separation_eq_iff_value_ae_eq I μ (halfSpaceBasis e) hrho.measurable hpos _ _).mpr
    apply Eventually.of_forall
    intro p
    change (P i).physical p * (Q i p * (raw I μ (halfSpaceBasis e) u).1 p) =
      Q i p * (raw I μ (halfSpaceBasis e) u).1 p
    by_cases hp : Q i p = 0
    · rw [hp, zero_mul, mul_zero]
    · rw [(P i).one_on_region (hQ i (subset_tsupport _ hp)), one_mul]
  · show (∑ i, SeparationQuotient.mk (v i)) = SeparationQuotient.mk u
    change (∑ i, SeparationQuotient.mkCLM ℝ (Carrier I μ (halfSpaceBasis e) rho δ) (v i)) = _
    rw [← map_sum]
    apply (separation_eq_iff_value_ae_eq I μ (halfSpaceBasis e) hrho.measurable hpos _ _).mpr
    have hval (s : Finset (Fin N)) (p : M) :
        (raw I μ (halfSpaceBasis e) (∑ i ∈ s, v i)).1 p =
          ∑ i ∈ s, Q i p * (raw I μ (halfSpaceBasis e) u).1 p := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, raw_zero, Prod.fst_zero, Pi.zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi, raw_add, Prod.fst_add, Pi.add_apply, ih]
        rfl
    apply Eventually.of_forall
    intro p
    rw [hval, ← Finset.sum_mul]
    by_cases hp : p ∈ S
    · have h1 : ∑ i : Fin N, Q i p = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using Q.sum_eq_one hp
      rw [h1, one_mul]
    · rw [hs p hp, mul_zero]

/-- Only support of the actual scalar is required for classical closure on
a whole compact physical region. The covector need not vanish pointwise off it. -/
theorem mem_closure_of_compact_scalar_support
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    {S : Set M} (hS : IsCompact S)
    (hs : ∀ p, p ∉ S → (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 p = 0) :
    SeparationQuotient.mk u ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) := by
  obtain ⟨N, P, v, hv, hsum⟩ := exists_patch_decomposition e μ hrho hpos u hS hs
  let C := (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
    (rho := rho) (δ := δ)).toLinearMap.range.topologicalClosure
  have hm (i : Fin N) : SeparationQuotient.mk (v i) ∈ C := by
    change SeparationQuotient.mk (v i) ∈ closure (range (toWeak _ μ (halfSpaceBasis e)))
    rw [← hv i]
    exact patch_cutoff_mem_closure e μ hrho hpos (P i) _
  have h := C.sum_mem (fun i (_ : i ∈ Finset.univ) ↦ hm i)
  rw [hsum] at h
  exact h

/-- Compact topological scalar support is sufficient; no support condition
is imposed on the chosen pointwise representative of the weak differential. -/
theorem mem_closure_of_hasCompactSupport
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    (hu : HasCompactSupport (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1) :
    SeparationQuotient.mk u ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) :=
  mem_closure_of_compact_scalar_support e μ hrho hpos u hu
    (fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp)

/-- Every compact smooth physical cutoff, without a single-chart support
restriction, takes the whole weak space into the original classical closure. -/
theorem cutoff_mem_closure {χ : M → ℝ}
    (hχ : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) hχ hχc hrho hpos x ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [cutoff_mk]
  apply mem_closure_of_hasCompactSupport e μ hrho hpos
  exact hχc.mul_right

end SteklovLean.WeakW12CompactDensity

/-- info: 'SteklovLean.WeakW12CompactDensity.zero_mem_model_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.zero_mem_model_boundary

/-- info: 'SteklovLean.WeakW12CompactDensity.patch_cutoff_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.patch_cutoff_mem_closure

/-- info: 'SteklovLean.WeakW12CompactDensity.exists_patch_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.exists_patch_decomposition

/-- info: 'SteklovLean.WeakW12CompactDensity.mem_closure_of_compact_scalar_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.mem_closure_of_compact_scalar_support

/-- info: 'SteklovLean.WeakW12CompactDensity.mem_closure_of_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.mem_closure_of_hasCompactSupport

/-- info: 'SteklovLean.WeakW12CompactDensity.cutoff_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactDensity.cutoff_mem_closure
