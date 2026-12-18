module

public import SteklovLean.ConformalFermiStageNormalJet

@[expose] public section

/-!
# Leibniz formula for each finite Fermi correction

Each correction multiplies a smooth normal cutoff by the difference of two
successive finite-order reflected functions. At every order supported by the
stage, its normal derivative is the exact finite Leibniz sum. No infinite
sum or smoothness of the final seam is claimed here.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiStageCorrection

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales
open ConformalFermiAnnulusCutoff
open ConformalFermiAnnulusDerivative
open ConformalFermiStageNormalJet

def correction {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) (p : Plane) : ℝ :=
  innerCutoff hφ hK s p.1 * stageDifference s φ p

theorem correction_normalFiber_contDiff
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) (θ : ℝ) :
    ContDiff ℝ s (fun u : ℝ => correction hφ hK s (u, θ)) := by
  have hline : ContDiff ℝ s (fun u : ℝ => ((u, θ) : Plane)) := by fun_prop
  have hdiff : ContDiff ℝ s (fun u : ℝ => stageDifference s φ (u, θ)) :=
    (stageDifference_contDiff hφ s).comp hline
  change ContDiff ℝ s (fun u : ℝ =>
    innerCutoff hφ hK s u * stageDifference s φ (u, θ))
  exact ((innerCutoff_contDiff hφ hK s).of_le (by simp)).mul hdiff

theorem correction_normalFiber_iteratedDeriv
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (hk : k ≤ s)
    (u θ : ℝ) :
    iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i (innerCutoff hφ hK s) u *
          iteratedDeriv (k - i)
            (fun v : ℝ => stageDifference s φ (v, θ)) u := by
  have hcut : ContDiffAt ℝ k (innerCutoff hφ hK s) u :=
    ((innerCutoff_contDiff hφ hK s).of_le (by simp)).contDiffAt
  have hline : ContDiff ℝ s (fun v : ℝ => ((v, θ) : Plane)) := by fun_prop
  have hdiff : ContDiffAt ℝ k
      (fun v : ℝ => stageDifference s φ (v, θ)) u :=
    (((stageDifference_contDiff hφ s).comp hline).of_le
      (by exact_mod_cast hk)).contDiffAt
  change iteratedDeriv k
    (fun v : ℝ => innerCutoff hφ hK s v * stageDifference s φ (v, θ)) u = _
  exact iteratedDeriv_fun_mul hcut hdiff

/-- The correction itself inherits the stage's weighted smallness on its
outer collar. -/
theorem correction_norm_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖correction hφ hK s (u, θ)‖ ≤
      (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
  have hdiff := stageDifference_normalJet_bound hφ hK s 0 (Nat.zero_le _) hu hθ
  simp only [iteratedDeriv_zero] at hdiff
  calc
    ‖correction hφ hK s (u, θ)‖ =
        innerCutoff hφ hK s u * ‖stageDifference s φ (u, θ)‖ := by
      rw [correction, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (innerCutoff_nonneg hφ hK s u)]
    _ ≤ ‖stageDifference s φ (u, θ)‖ := by
      nlinarith [innerCutoff_le_one hφ hK s u,
        innerCutoff_nonneg hφ hK s u, norm_nonneg (stageDifference s φ (u, θ))]
    _ ≤ (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := hdiff

/-- A quantitative normal-jet bound for each correction. The finite sum
records every Leibniz term and is the input for the subsequent summability
argument. -/
theorem correction_normalJet_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (hk : k ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        ‖(k.choose i : ℝ)‖ *
          (cutoffDerivativeConstant hφ hK i *
            (2 * (radius hφ hK s)⁻¹) ^ i) *
          ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) := by
  rw [correction_normalFiber_iteratedDeriv hφ hK s k hk u θ]
  calc
    ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i (innerCutoff hφ hK s) u *
          iteratedDeriv (k - i)
            (fun v : ℝ => stageDifference s φ (v, θ)) u‖ ≤
        ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℝ) * iteratedDeriv i (innerCutoff hφ hK s) u *
            iteratedDeriv (k - i)
              (fun v : ℝ => stageDifference s φ (v, θ)) u‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hks : k - i ≤ s := (Nat.sub_le k i).trans hk
      have hA := cutoffDerivativeConstant_bound hφ hK i s u
      have hB := stageDifference_normalJet_bound hφ hK s (k - i) hks hu hθ
      rw [norm_mul, norm_mul]
      gcongr
      · have hr : 0 ≤ (radius hφ hK s)⁻¹ :=
          inv_nonneg.mpr (radius_pos hφ hK s).le
        have hCpos := cutoffDerivativeConstant_pos hφ hK i
        positivity

theorem correction_eventually_zero
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ∀ᶠ s : ℕ in atTop, correction hφ hK s (u, θ) = 0 := by
  filter_upwards [innerCutoff_eventually_zero hφ hK hu] with s hs
  simp [correction, hs]

end SteklovLean.ConformalFermiStageCorrection

/-- info: 'SteklovLean.ConformalFermiStageCorrection.correction_normalFiber_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiStageCorrection.correction_normalFiber_iteratedDeriv

/-- info: 'SteklovLean.ConformalFermiStageCorrection.correction_normalJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiStageCorrection.correction_normalJet_bound
