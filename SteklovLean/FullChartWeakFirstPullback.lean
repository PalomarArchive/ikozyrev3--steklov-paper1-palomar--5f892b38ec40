module

public import SteklovLean.HalfSpaceWeakFirstCalculus
public import SteklovLean.FullChartPlanePullbackWeak
public import SteklovLean.FullChartBoundaryTransitionLimits

@[expose] public section

/-! # Actual chart pullback of first-order weak data and its scalar trace
The physical transition acts on the value and both first weak derivatives.
All derivative identities and the transformed approximation are constructed;
no second weak derivative or boundary compatibility is supplied.
-/
noncomputable section
open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartWeakFirstPullback
open FullChartBoundaryPullbackApprox FullChartPlanePullbackJet FullChartPlanePullbackWeak
open FullChartPlaneTransitionL2 FullChartBoundaryTransition HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceWithinApprox
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstCalculus
open WeakDeriv WeakDerivativeLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {χ f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
  (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)

include hz hw hχ hχc hχU in
/-- Both literal first derivatives of the transformed smooth sequence
converge to the genuine covector pullback of the first weak data. -/
theorem first_tendsto (A : Approx f g) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial
      (localizedPullback e z w c d χ (A.seq n)) i x - firstPullback e z w c d χ f g i x) 2
        (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have H := firstPullback_tendsto e z w c d hz hw hχ hχc hχU A.seq_value_memLp
    A.seq_first_memLp A.value_memLp A.first_memLp A.tendsto_value A.tendsto_first i
  refine H.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [withinPartial_eq_firstPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU i hx]

include hz hw hχ hχc hχU in
/-- The first weak chain/product rule follows from the original first
approximation, with the actual chart Jacobian and no second weak input. -/
theorem weakLine_pullback (A : Approx f g) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 volume (localizedPullback e z w c d χ f)
      (firstPullback e z w c d χ f g i) (coordinateAxis i) openUpperHalfPlane := by
  let P := fun n ↦ localizedPullback e z w c d χ (A.seq n)
  have hP : ∀ n, ContDiffOn ℝ 1 (P n) upperHalfPlane := fun n ↦
    (contDiffOn_localizedPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU).of_le (by norm_num)
  have hPc := fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)
  have h0 := fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (hP n).continuousOn (hPc n) 2
  have h1 := fun n ↦ memLp_withinPartial (hP n) (hPc n) i 2
  have hf := localizedPullback_memLp e z w c d hz hw hχ.continuous hχc hχU A.value_memLp
  have hg := firstPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp i
  have hlocal {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane))
      {K : Set CoordinatePlane} (hK : K ⊆ openUpperHalfPlane) : MemLp q 2 (volume.restrict K) :=
    hq.mono_measure (Measure.restrict_mono (hK.trans open_upper_subset) (le_refl volume))
  apply weakLine_of_tendstoLocallyL2 volume
    (fun n ↦ ⟨weak_withinPartial (hP n) i, fun K _ hKU ↦ ⟨hlocal (h0 n) hKU, hlocal (h1 n) hKU⟩⟩)
    (fun K _ hKU ↦ ⟨hlocal hf hKU, hlocal hg hKU⟩)
  · exact local_convergence h0 hf (localizedPullback_tendsto e z w c d hz hw hχ.continuous hχc hχU
      A.seq_value_memLp A.value_memLp A.tendsto_value)
  · exact local_convergence h1 hg (first_tendsto e z w c d hz hw hχ hχc hχU A i)

include hz hw hχ hχc hχU in
/-- The actual transformed first weak data admit a constructed compact
smooth first approximation, without any transformed trace premise. -/
def pullbackApprox (A : Approx f g) :
    Approx (localizedPullback e z w c d χ f) (firstPullback e z w c d χ f g) := by
  apply approx (localizedPullback_memLp e z w c d hz hw hχ.continuous hχc hχU A.value_memLp)
    (firstPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp)
    (fun i ↦ (weakLine_pullback e z w c d hz hw hχ hχc hχU A i).1)
  refine HasCompactSupport.intro (hasCompactSupport_localizedPullback e z w c d hχc f) ?_
  intro x hx
  by_cases hxu : x ∈ upperHalfPlane
  · rw [indicator_of_mem hxu]
    exact image_eq_zero_of_notMem_tsupport hx
  · exact indicator_of_notMem hxu _

/-- Literal boundary values of the originally pulled-back smooth sequence
converge to the trace of the constructed transformed first approximation. -/
theorem pullback_trace_limit (A : Approx f g) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ localizedPullback e z w c d χ (A.seq n) (boundaryPoint t) -
      trace (pullbackApprox e z w c d hz hw hχ hχc hχU A) t) 2 volume).toReal)
      atTop (𝓝 0) := by
  apply literal_trace_tendsto (pullbackApprox e z w c d hz hw hχ hχc hχU A)
    (fun n ↦ (contDiffOn_localizedPullback e z w c d hz hχ
      ((A.seq_contDiff n).of_le (by norm_num)) hχU).of_le (by norm_num))
    (fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n))
  · exact localizedPullback_tendsto e z w c d hz hw hχ.continuous hχc hχU
      A.seq_value_memLp A.value_memLp A.tendsto_value
  · exact first_tendsto e z w c d hz hw hχ hχc hχU A 0

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

/-- The actual first trace transforms by the true physical boundary
parameter change on every compact overlap. This is a conclusion, not input. -/
theorem trace_pullback_ae_on {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)
    (A : Approx f g) :
    trace (pullbackApprox e z w c d hz hw hχ hχc hχU A) =ᵐ[volume.restrict K]
      fun t ↦ χ (boundaryPoint t) * trace A (transition e z w c d t) := by
  let B := pullbackApprox e z w c d hz hw hχ hχc hχU A
  let s := fun n t ↦ localizedPullback e z w c d χ (A.seq n) (boundaryPoint t)
  have hP := fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ
    ((A.seq_contDiff n).of_le (by norm_num)) hχU
  have hs : ∀ n, MemLp (s n) 2 volume := fun n ↦ memLp_boundary (hP n).continuousOn
    (hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)) 2
  have hb := Lp.memLp (trace B)
  have hrestrict : Tendsto (fun n ↦ (eLpNorm (fun t ↦ s n t - trace B t) 2
      (volume.restrict K)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _
      (pullback_trace_limit e z w c d hz hw hχ hχc hχU A)
    intro n
    exact ENNReal.toReal_mono ((hs n).sub hb).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have hc := (HalfSpaceWithinGreen.continuous_boundary hχ.continuous.continuousOn).continuousOn (s := K)
  have hsrc := fun n ↦ HalfSpaceWeakTraceOperator.traceMemLp (smoothCore A n)
  have hm := FullChartBoundaryTransitionLimits.weighted_pullback_memLp e z w c d hz hw hK hKU _ hc
    (Lp.memLp (trace A))
  have H := FullChartBoundaryTransitionLimits.weighted_pullback_tendsto e z w c d hz hw hK hKU _ hc
    hsrc (Lp.memLp (trace A)) (tendsto_boundary A)
  have H' : Tendsto (fun n ↦ (eLpNorm (fun t ↦ s n t - χ (boundaryPoint t) *
      trace A (transition e z w c d t)) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
    refine H.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    exact .of_forall fun t ↦ congrArg (fun a : ℝ ↦ a - χ (boundaryPoint t) *
      trace A (transition e z w c d t))
      (localizedPullback_boundary e z w c d hz hw (A.seq n) hχU t).symm
  exact (MemLp.toLp_eq_toLp_iff (hb.restrict K) hm).mp (tendsto_nhds_unique
    ((tendsto_toLp_iff (fun n ↦ (hs n).restrict K) (hb.restrict K)).mpr hrestrict)
    ((tendsto_toLp_iff (fun n ↦ (hs n).restrict K) hm).mpr H'))

end SteklovLean.FullChartWeakFirstPullback

/-- info: 'SteklovLean.FullChartWeakFirstPullback.first_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartWeakFirstPullback.first_tendsto

/-- info: 'SteklovLean.FullChartWeakFirstPullback.weakLine_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartWeakFirstPullback.weakLine_pullback

/-- info: 'SteklovLean.FullChartWeakFirstPullback.pullbackApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartWeakFirstPullback.pullbackApprox

/-- info: 'SteklovLean.FullChartWeakFirstPullback.pullback_trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartWeakFirstPullback.pullback_trace_limit

/-- info: 'SteklovLean.FullChartWeakFirstPullback.trace_pullback_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartWeakFirstPullback.trace_pullback_ae_on
