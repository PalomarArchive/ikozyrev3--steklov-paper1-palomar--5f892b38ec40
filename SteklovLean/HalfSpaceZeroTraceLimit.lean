module

public import SteklovLean.HalfSpaceWeakFirstCalculus

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.HalfSpaceZeroTraceLimit
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstCalculus

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {F : ℕ → CoordinatePlane → ℝ}

/-- Zero literal boundary values pass to the first-order weak trace using
only interior value and normal-derivative convergence. -/
theorem trace_zero (A : Approx f g)
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) upperHalfPlane)
    (hFc : ∀ n, HasCompactSupport (F n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hb : ∀ n t, F n (boundaryPoint t) = 0) : trace A = 0 := by
  have ht := trace_tendsto A (fun n ↦ withinApprox (hF n) (hFc n)) hv hd
  have hz (n : ℕ) : trace (withinApprox (hF n) (hFc n)) = 0 := by
    apply Lp.ext
    filter_upwards [trace_withinApprox (hF n) (hFc n), Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht hz
    exact ht.trans ((hb n t).trans hz.symm)
  have h := ht.congr hz
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- No approximation or boundary trace is assumed for the weak input:
first-order weak data construct its trace, and an interior-convergent
zero-boundary classical sequence proves that trace is zero. -/
theorem weakTrace_zero
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f))
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) upperHalfPlane)
    (hFc : ∀ n, HasCompactSupport (F n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hb : ∀ n t, F n (boundaryPoint t) = 0) : weakTrace hf hg H hfc = 0 :=
  trace_zero (approx hf hg H hfc) hF hFc hv hd hb

end SteklovLean.HalfSpaceZeroTraceLimit

/-- info: 'SteklovLean.HalfSpaceZeroTraceLimit.trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceZeroTraceLimit.trace_zero

/-- info: 'SteklovLean.HalfSpaceZeroTraceLimit.weakTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceZeroTraceLimit.weakTrace_zero
