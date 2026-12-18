module

public import SteklovLean.HalfSpaceZeroTraceLimit

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.HalfSpaceClassicalTraceLimit
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox HalfSpaceWeakFirstCalculus WeakDeriv WeakDerivativeLimits
open HalfSpaceWeakFirstTrace

/-- Interior convergence of actual classical derivatives derives the weak
first identities and convergence of genuine traces, for unrestricted boundary values. -/
theorem exists_weak_trace_limit {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {F : ℕ → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (hfc : HasCompactSupport (upperHalfPlane.indicator f))
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) upperHalfPlane)
    (hFc : ∀ n, HasCompactSupport (F n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) i x - g i x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    :
    ∃ H : ∀ i, HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane,
      Tendsto (fun n ↦ trace (withinApprox (hF n) (hFc n))) atTop
        (𝓝 (weakTrace hf hg H hfc)) := by
  have hmemF (n : ℕ) : MemLp (F n) 2 (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper (hF n).continuousOn (hFc n) 2
  have hmemD (n : ℕ) (i : Fin 2) : MemLp (withinPartial (F n) i) 2 (volume.restrict upperHalfPlane) :=
    memLp_withinPartial (hF n) (hFc n) i 2
  have H (i : Fin 2) : HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane := by
    have hw : ∀ n, HasWeakLineDerivAtOnLocallyL2 volume (F n) (withinPartial (F n) i)
        (coordinateAxis i) openUpperHalfPlane := by
      intro n
      refine ⟨weak_withinPartial (hF n) i, fun K hK hKU ↦ ?_⟩
      have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
      exact ⟨(hmemF n).mono_measure hm, (hmemD n i).mono_measure hm⟩
    have hlocal : ∀ K : Set CoordinatePlane, IsCompact K → K ⊆ openUpperHalfPlane →
        MemLp f 2 (volume.restrict K) ∧ MemLp (g i) 2 (volume.restrict K) := by
      intro K hK hKU
      have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
      exact ⟨hf.mono_measure hm, (hg i).mono_measure hm⟩
    exact (weakLine_of_tendstoLocallyL2 volume hw hlocal
      (local_convergence hmemF hf hv) (local_convergence (fun n ↦ hmemD n i) (hg i) (hd i))).1
  exact ⟨H, trace_tendsto (HalfSpaceWeakFirstApprox.approx hf hg H hfc)
    (fun n ↦ withinApprox (hF n) (hFc n)) hv (hd 0)⟩

end SteklovLean.HalfSpaceClassicalTraceLimit

/-- info: 'SteklovLean.HalfSpaceClassicalTraceLimit.exists_weak_trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceClassicalTraceLimit.exists_weak_trace_limit
