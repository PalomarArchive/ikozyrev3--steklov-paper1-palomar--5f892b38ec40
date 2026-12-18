module

public import SteklovLean.HalfSpaceWeakFirstApprox
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Shrinking support control for inward weak first-order approximation

The inward shift and kernel enlarge a scalar support by at most three kernel
radii. Every compact support in an open chart buffer therefore admits one
common compact buffer for all sufficiently late approximants and their first
derivatives. The index and buffer are chosen before the input function.
-/
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap Metric
open scoped Topology ContDiff ENNReal Pointwise

namespace SteklovLean.HalfSpaceWeakFirstSupport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceMollifierApprox
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox

/-- The inward translation has norm at most twice the kernel radius. -/
theorem norm_inwardShift_le (n : ℕ) : ‖inwardShift n‖ ≤ 2 * (bumpN n).rOut := by
  have ha : ‖coordinateAxis 0‖ ≤ (1 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp [coordinateAxis_apply]
  rw [inwardShift, norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (bumpN n).rOut_pos.le)]
  nlinarith [(bumpN n).rOut_pos]

/-- Each inward approximant lies in the shrinking three-radius enlargement
of the original support set; the original scalar need not be regular. -/
theorem support_in_cthickening {f : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hf : tsupport f ⊆ K) (n : ℕ) :
    tsupport (smoothSeq f n) ⊆ cthickening (3 * (bumpN n).rOut) K := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  have hx' : x + inwardShift n ∈ support (mollifierSeq f n) := hx
  have hc : x + inwardShift n ∈ support f + support (molliK n) :=
    support_convolution_subset (lsmul ℝ ℝ) (f := f) (g := molliK n) (μ := volume) hx'
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  have hb' : b ∈ Metric.closedBall (0 : CoordinatePlane) (bumpN n).rOut := by
    simpa only [molliK, ContDiffBump.tsupport_normed_eq] using subset_tsupport _ hb
  have hbn : ‖b‖ ≤ (bumpN n).rOut := by simpa using hb'
  have he : x - a = b - inwardShift n := by
    have h := congrArg (fun y : CoordinatePlane ↦ y - a - inwardShift n) hab
    dsimp only at h
    abel_nf at h ⊢
    exact h.symm
  apply mem_cthickening_of_dist_le x a _ K (hf (subset_tsupport _ ha))
  rw [dist_eq_norm, he]
  have ht := norm_sub_le b (inwardShift n)
  linarith [norm_inwardShift_le n]

/-- One compact buffer and one index work for all scalar inputs supported
in K, including every first derivative of their inward approximants. -/
theorem exists_common_buffer {K U : Set CoordinatePlane} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (L : Set CoordinatePlane) (N : ℕ), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∀ f : CoordinatePlane → ℝ, tsupport f ⊆ K → ∀ n ≥ N,
        tsupport (smoothSeq f n) ⊆ L ∧
        ∀ i : Fin 2, tsupport (fun x ↦ fderiv ℝ (smoothSeq f n) x (coordinateAxis i)) ⊆ L := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  have ht : Tendsto (fun n ↦ 3 * (bumpN n).rOut) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_bumpN_rOut.const_mul 3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨cthickening ε K, N, hK.cthickening, self_subset_cthickening K, hεU, ?_⟩
  intro f hf n hn
  have hs := (support_in_cthickening hf n).trans (cthickening_mono (hN n hn).le K)
  exact ⟨hs, fun i ↦ (tsupport_fderiv_apply_subset ℝ (coordinateAxis i)).trans hs⟩

/-- The constructed first-order approximation inherits that same support
control from its actual restricted scalar, with no derivative-support input. -/
theorem approx_support_in_buffer {K U : Set CoordinatePlane} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (L : Set CoordinatePlane) (N : ℕ), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∀ (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
        (hf : MemLp f 2 (volume.restrict upperHalfPlane))
        (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
        (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
        (hfc : HasCompactSupport (upperHalfPlane.indicator f)),
        tsupport (upperHalfPlane.indicator f) ⊆ K → ∀ n ≥ N,
          tsupport ((approx hf hg H hfc).seq n) ⊆ L ∧
          ∀ i : Fin 2, tsupport (fun x ↦ fderiv ℝ ((approx hf hg H hfc).seq n) x
            (coordinateAxis i)) ⊆ L := by
  obtain ⟨L, N, hL, hKL, hLU, hs⟩ := exists_common_buffer hK hU hKU
  exact ⟨L, N, hL, hKL, hLU, fun f _ _ _ _ _ hf n hn ↦ hs (upperHalfPlane.indicator f) hf n hn⟩

end SteklovLean.HalfSpaceWeakFirstSupport

/-- info: 'SteklovLean.HalfSpaceWeakFirstSupport.norm_inwardShift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstSupport.norm_inwardShift_le

/-- info: 'SteklovLean.HalfSpaceWeakFirstSupport.support_in_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstSupport.support_in_cthickening

/-- info: 'SteklovLean.HalfSpaceWeakFirstSupport.exists_common_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstSupport.exists_common_buffer

/-- info: 'SteklovLean.HalfSpaceWeakFirstSupport.approx_support_in_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstSupport.approx_support_in_buffer
