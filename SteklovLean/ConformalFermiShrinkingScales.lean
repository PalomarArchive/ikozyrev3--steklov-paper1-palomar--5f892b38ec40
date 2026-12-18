module

public import SteklovLean.ConformalFermiWeightedJetScale
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# A decreasing diagonal sequence of Fermi collar scales

At stage `s` compare reflection orders `3s+3` and `3(s+1)+3`. The
weighted common-width theorem supplies a positive scale controlling all
full jets through order `s` by `2^(-s-1) u^(s+1)` on a compact angular set.
Taking recursive minima gives one strictly shrinking positive sequence of
such scales. No cutoff product or infinite sum is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiShrinkingScales

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiWeightedJetScale

def reflectionOrder (s : ℕ) : ℕ := 3 * s + 3

theorem stage_exists
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ j ≤ s, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (joinedProduct (reflectionOrder s) φ) (u, θ) -
          iteratedFDeriv ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) (u, θ)‖ ≤
          (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
  have h₁ : s + s + 2 ≤ reflectionOrder s := by
    unfold reflectionOrder
    omega
  have h₂ : s + s + 2 ≤ reflectionOrder (s + 1) := by
    unfold reflectionOrder
    omega
  exact finiteReflections_weighted_common_width hφ
    (reflectionOrder s) (reflectionOrder (s + 1)) s s h₁ h₂ hK (by positivity)

def stageWidth {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) : ℝ :=
  Classical.choose (stage_exists hφ hK s)

theorem stageWidth_pos {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    0 < stageWidth hφ hK s :=
  (Classical.choose_spec (stage_exists hφ hK s)).1

theorem stageWidth_bound {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    ∀ u ∈ Icc (0 : ℝ) (stageWidth hφ hK s), ∀ j ≤ s, ∀ θ ∈ K,
      ‖iteratedFDeriv ℝ j (joinedProduct (reflectionOrder s) φ) (u, θ) -
        iteratedFDeriv ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) (u, θ)‖ ≤
        (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) :=
  (Classical.choose_spec (stage_exists hφ hK s)).2.2

/-- Recursively shrink below both the preceding half-width and the new
stage's admissible width. -/
def radius {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) : ℕ → ℝ
  | 0 => min (1 / 2) (stageWidth hφ hK 0 / 2)
  | s + 1 => min (radius hφ hK s / 2)
      (stageWidth hφ hK (s + 1) / 2)

theorem radius_pos {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    0 < radius hφ hK s := by
  induction s with
  | zero =>
      change 0 < min (1 / 2 : ℝ) (stageWidth hφ hK 0 / 2)
      exact lt_min (by norm_num) (by positivity [stageWidth_pos hφ hK 0])
  | succ s ih =>
      change 0 < min (radius hφ hK s / 2)
        (stageWidth hφ hK (s + 1) / 2)
      exact lt_min (by positivity) (by positivity [stageWidth_pos hφ hK (s + 1)])

theorem radius_le_stageWidth {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) : radius hφ hK s ≤ stageWidth hφ hK s := by
  cases s with
  | zero =>
      change min (1 / 2 : ℝ) (stageWidth hφ hK 0 / 2) ≤ _
      have h := min_le_right (1 / 2 : ℝ) (stageWidth hφ hK 0 / 2)
      linarith [stageWidth_pos hφ hK 0]
  | succ s =>
      change min (radius hφ hK s / 2)
        (stageWidth hφ hK (s + 1) / 2) ≤ _
      have h := min_le_right (radius hφ hK s / 2)
        (stageWidth hφ hK (s + 1) / 2)
      linarith [stageWidth_pos hφ hK (s + 1)]

theorem radius_succ_le_half {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) :
    radius hφ hK (s + 1) ≤ radius hφ hK s / 2 := by
  change min (radius hφ hK s / 2)
    (stageWidth hφ hK (s + 1) / 2) ≤ _
  exact min_le_left _ _

theorem radius_succ_lt {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) :
    radius hφ hK (s + 1) < radius hφ hK s := by
  have h := radius_succ_le_half hφ hK s
  linarith [radius_pos hφ hK s]

/-- The transition annulus at every stage has strictly positive width. -/
def annulusWidth {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) : ℝ := radius hφ hK s - radius hφ hK (s + 1)

theorem annulusWidth_pos {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) : 0 < annulusWidth hφ hK s := by
  exact sub_pos.mpr (radius_succ_lt hφ hK s)

theorem radius_stage_bound {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) :
    ∀ u ∈ Icc (0 : ℝ) (radius hφ hK s), ∀ j ≤ s, ∀ θ ∈ K,
      ‖iteratedFDeriv ℝ j (joinedProduct (reflectionOrder s) φ) (u, θ) -
        iteratedFDeriv ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) (u, θ)‖ ≤
        (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
  intro u hu
  exact stageWidth_bound hφ hK s u
    ⟨hu.1, hu.2.trans (radius_le_stageWidth hφ hK s)⟩

theorem radius_geometric {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    (s : ℕ) : radius hφ hK s ≤ (1 / 2 : ℝ) ^ (s + 1) := by
  induction s with
  | zero =>
      change min (1 / 2 : ℝ) (stageWidth hφ hK 0 / 2) ≤ _
      simpa using (min_le_left (1 / 2 : ℝ) (stageWidth hφ hK 0 / 2))
  | succ s ih =>
      calc
        radius hφ hK (s + 1) ≤ radius hφ hK s / 2 :=
          radius_succ_le_half hφ hK s
        _ ≤ (1 / 2 : ℝ) ^ (s + 1) / 2 := by gcongr
        _ = (1 / 2 : ℝ) ^ (s + 1 + 1) := by rw [pow_succ]; ring

theorem radius_tendsto_zero {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (radius hφ hK) atTop (𝓝 (0 : ℝ)) := by
  apply squeeze_zero
  · exact fun s => (radius_pos hφ hK s).le
  · exact radius_geometric hφ hK
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num :
      0 ≤ (1 / 2 : ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)

end SteklovLean.ConformalFermiShrinkingScales

/-- info: 'SteklovLean.ConformalFermiShrinkingScales.radius_stage_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiShrinkingScales.radius_stage_bound

/-- info: 'SteklovLean.ConformalFermiShrinkingScales.radius_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiShrinkingScales.radius_tendsto_zero

/-- info: 'SteklovLean.ConformalFermiShrinkingScales.annulusWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiShrinkingScales.annulusWidth_pos
