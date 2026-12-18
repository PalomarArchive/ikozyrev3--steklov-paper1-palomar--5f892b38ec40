module

public import SteklovLean.HalfSpaceInwardMollifier

@[expose] public section

/-!
# One tangential support bound for inward smooth approximation

The inward displacement has zero tangential component. Consequently one strip
contains every mollification of every scalar supported in a fixed compact set,
as well as its first and second derivatives. The strip is independent of both
the scalar and the approximation index; this is needed for a common Fourier
normalization and estimates on differences of approximations.
-/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped Pointwise

namespace SteklovLean.HalfSpaceInwardSupport

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceMollifierApprox
open HalfSpaceInwardMollifier

theorem inwardShift_one (n : ℕ) : inwardShift n 1 = 0 := by
  simp [inwardShift, coordinateAxis_apply]

private theorem radius_le_one (n : ℕ) : (bumpN n).rOut ≤ 1 := by
  rw [bumpN_rOut, div_le_one (by positivity)]
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Convolution enlarges tangential support by at most the kernel radius;
the inward translation adds nothing to that enlargement. -/
theorem tsupport_smoothSeq_subset_strip {f : CoordinatePlane → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ {x | |x 1| ≤ R}) (n : ℕ) :
    tsupport (smoothSeq f n) ⊆ {x | |x 1| ≤ R + 1} := by
  apply closure_minimal
  · intro x hx
    have hx' : x + inwardShift n ∈ support (mollifierSeq f n) := hx
    have hconv : x + inwardShift n ∈ support f + support (molliK n) :=
      support_convolution_subset (lsmul ℝ ℝ)
        (f := f) (g := molliK n) (μ := volume) hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hconv
    have ha' : |a 1| ≤ R := hf (subset_tsupport _ ha)
    have hb' : b ∈ Metric.closedBall (0 : CoordinatePlane) (bumpN n).rOut := by
      simpa only [molliK, ContDiffBump.tsupport_normed_eq] using subset_tsupport _ hb
    have hbRadius : ‖b‖ ≤ (bumpN n).rOut := by simpa using hb'
    have hbNorm : ‖b‖ ≤ 1 := hbRadius.trans (radius_le_one n)
    have hbOne : |b 1| ≤ ‖b‖ := by simpa using norm_le_pi_norm b 1
    have hcoord : a 1 + b 1 = x 1 := by
      simpa only [Pi.add_apply, inwardShift_one, add_zero] using congrFun hab 1
    change |x 1| ≤ R + 1
    rw [← hcoord]
    exact (abs_add_le _ _).trans (add_le_add ha' (hbOne.trans hbNorm))
  · exact isClosed_le (by fun_prop) continuous_const

/-- All first and second derivative supports lie in the same fixed strip. -/
theorem jet_support_subset_strip {f : CoordinatePlane → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ {x | |x 1| ≤ R}) (n : ℕ) :
    tsupport (smoothSeq f n) ⊆ {x | |x 1| ≤ R + 1} ∧
    (∀ i : Fin 2, tsupport (fun x ↦ fderiv ℝ (smoothSeq f n) x (coordinateAxis i))
      ⊆ {x | |x 1| ≤ R + 1}) ∧
    (∀ i j : Fin 2, tsupport (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (smoothSeq f n) y (coordinateAxis i)) x (coordinateAxis j))
      ⊆ {x | |x 1| ≤ R + 1}) := by
  have h := tsupport_smoothSeq_subset_strip hf n
  refine ⟨h, fun i ↦ (tsupport_fderiv_apply_subset ℝ (coordinateAxis i)).trans h, ?_⟩
  exact fun i j ↦ (tsupport_fderiv_apply_subset ℝ (coordinateAxis j)).trans
    ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)).trans h)

/-- A common compact support set supplies one bound for an entire family. -/
theorem exists_common_strip {K : Set CoordinatePlane} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ f : CoordinatePlane → ℝ, tsupport f ⊆ K →
      tsupport f ⊆ {x | |x 1| ≤ R} := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun f hf x hx ↦ ?_⟩
  have hxNorm : |x 1| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 1
  exact hxNorm.trans (hbound x (hf hx))

/-- info: 'SteklovLean.HalfSpaceInwardSupport.inwardShift_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inwardShift_one

/-- info: 'SteklovLean.HalfSpaceInwardSupport.tsupport_smoothSeq_subset_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tsupport_smoothSeq_subset_strip

/-- info: 'SteklovLean.HalfSpaceInwardSupport.jet_support_subset_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jet_support_subset_strip

/-- info: 'SteklovLean.HalfSpaceInwardSupport.exists_common_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_strip

end SteklovLean.HalfSpaceInwardSupport
