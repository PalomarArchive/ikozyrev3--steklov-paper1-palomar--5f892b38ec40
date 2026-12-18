module

public import SteklovLean.ConformalFermiShrinkingScales
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Smooth cutoffs on the shrinking Fermi annuli

The inner cutoff is one below the next radius and zero above the current
radius. Thus each correction to a finite reflection is supported in the
collar where its stage estimate applies. This file does not sum the
corrections or assert smoothness of their limit at the seam.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiAnnulusCutoff

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales

/-- Smooth transition from zero at `a` to one at `b`. -/
def smoothStep (a b u : ℝ) : ℝ :=
  Real.smoothTransition ((u - a) / (b - a))

theorem smoothStep_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (smoothStep a b) := by
  unfold smoothStep
  fun_prop

theorem smoothStep_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ a) :
    smoothStep a b u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_pos.mpr hab).le

theorem smoothStep_one {a b u : ℝ} (hab : a < b) (hu : b ≤ u) :
    smoothStep a b u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (one_le_div (sub_pos.mpr hab)).2 (by linarith)

theorem smoothStep_nonneg (a b u : ℝ) : 0 ≤ smoothStep a b u :=
  Real.smoothTransition.nonneg _

theorem smoothStep_le_one (a b u : ℝ) : smoothStep a b u ≤ 1 :=
  Real.smoothTransition.le_one _

/-- A stage cutoff equal to one nearer the old seam, vanishing beyond
the current radius. -/
def innerCutoff {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) (u : ℝ) : ℝ :=
  1 - smoothStep (radius hφ hK (s + 1)) (radius hφ hK s) u

theorem innerCutoff_contDiff {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) : ContDiff ℝ ∞ (innerCutoff hφ hK s) := by
  unfold innerCutoff
  exact contDiff_const.sub (smoothStep_contDiff _ _)

theorem innerCutoff_one {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) {u : ℝ} (hu : u ≤ radius hφ hK (s + 1)) :
    innerCutoff hφ hK s u = 1 := by
  simp [innerCutoff, smoothStep_zero (radius_succ_lt hφ hK s) hu]

theorem innerCutoff_zero {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) {u : ℝ} (hu : radius hφ hK s ≤ u) :
    innerCutoff hφ hK s u = 0 := by
  simp [innerCutoff, smoothStep_one (radius_succ_lt hφ hK s) hu]

theorem innerCutoff_nonneg {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) (u : ℝ) : 0 ≤ innerCutoff hφ hK s u := by
  exact sub_nonneg.mpr (smoothStep_le_one _ _ _)

theorem innerCutoff_le_one {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) (u : ℝ) : innerCutoff hφ hK s u ≤ 1 := by
  exact sub_le_self _ (smoothStep_nonneg _ _ _)

/-- At every point strictly inside the new side, only finitely many stage
cutoffs can contribute. -/
theorem innerCutoff_eventually_zero {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ s : ℕ in atTop, innerCutoff hφ hK s u = 0 := by
  filter_upwards [(radius_tendsto_zero hφ hK).eventually_lt_const hu] with s hs
  exact innerCutoff_zero hφ hK s hs.le

end SteklovLean.ConformalFermiAnnulusCutoff

/-- info: 'SteklovLean.ConformalFermiAnnulusCutoff.innerCutoff_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAnnulusCutoff.innerCutoff_contDiff

/-- info: 'SteklovLean.ConformalFermiAnnulusCutoff.innerCutoff_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAnnulusCutoff.innerCutoff_eventually_zero
