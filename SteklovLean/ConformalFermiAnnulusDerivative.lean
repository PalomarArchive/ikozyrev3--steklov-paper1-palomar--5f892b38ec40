module

public import SteklovLean.ConformalFermiAnnulusCutoff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Derivative scaling for Fermi annulus cutoffs

The normal derivatives of a rescaled smooth transition acquire exactly one
inverse annulus width per derivative. The transition profile has bounded
derivatives of every fixed order on the real line.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiAnnulusDerivative

open ConformalFermiAnnulusCutoff
open ConformalFermiShrinkingScales
open ProductHalfPlaneC1Splice

/-- Each fixed derivative of Mathlib's smooth transition has a global
bound. Outside `[0,1]` the profile is locally constant. -/
theorem smoothTransition_iteratedDeriv_bounded (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, ‖iteratedDeriv k Real.smoothTransition x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := k)).continuous_iteratedDeriv' k).continuousOn
  refine ⟨max 1 C₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hlocal : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hlocal.iteratedDeriv_eq k]
    simp
  · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.symm.le, by norm_num [hx]⟩
    exact (hC₀ x hxI).trans (le_max_right _ _)
  · rcases lt_trichotomy x 1 with h1 | h1 | h1
    · exact (hC₀ x ⟨hx.le, h1.le⟩).trans (le_max_right _ _)
    · exact (hC₀ x ⟨hx.le, h1.le⟩).trans (le_max_right _ _)
    · have hlocal : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => 1 := by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [hlocal.iteratedDeriv_eq k]
      cases k with
      | zero => simp [iteratedDeriv_const]
      | succ k => simp [iteratedDeriv_const]

theorem smoothStep_iteratedDeriv (a b : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (smoothStep a b) u =
      (b - a)⁻¹ ^ k *
        iteratedDeriv k Real.smoothTransition ((u - a) / (b - a)) := by
  have heq : smoothStep a b =
      fun u : ℝ => Real.smoothTransition ((b - a)⁻¹ * (u - a)) := by
    funext u
    simp [smoothStep, div_eq_mul_inv, mul_comm]
  rw [heq]
  calc
    iteratedDeriv k (fun u => Real.smoothTransition ((b - a)⁻¹ * (u - a))) u =
        iteratedDeriv k (fun u => (fun v =>
          Real.smoothTransition ((b - a)⁻¹ * v)) (u - a)) u := rfl
    _ = iteratedDeriv k (fun v => Real.smoothTransition ((b - a)⁻¹ * v))
          (u - a) := by
        exact congrFun (iteratedDeriv_comp_sub_const (n := k)
          (f := fun v : ℝ => Real.smoothTransition ((b - a)⁻¹ * v))
          (s := a)) u
    _ = (b - a)⁻¹ ^ k *
          iteratedDeriv k Real.smoothTransition ((u - a) / (b - a)) := by
        rw [iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := k))]
        simp [div_eq_mul_inv, mul_comm]

/-- A fixed derivative of the rescaled transition is bounded by the
corresponding inverse power of its annulus width. -/
theorem smoothStep_iteratedDeriv_bound {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖iteratedDeriv k (smoothStep a b) u‖ ≤ C * (b - a)⁻¹ ^ k := by
  obtain ⟨C, hCpos, hC⟩ := smoothTransition_iteratedDeriv_bounded k
  refine ⟨C, hCpos, ?_⟩
  intro u
  rw [smoothStep_iteratedDeriv, norm_mul]
  have hw : 0 < b - a := sub_pos.mpr hab
  rw [Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hw]
  calc
    (b - a)⁻¹ ^ k *
        ‖iteratedDeriv k Real.smoothTransition ((u - a) / (b - a))‖ ≤
        (b - a)⁻¹ ^ k * C := by
          exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ = C * (b - a)⁻¹ ^ k := by ring

/-- Positive-order derivatives of each actual stage cutoff satisfy the
same inverse-width estimate. The constant depends only on the derivative
order, not on the stage, the input function or the angular compactum. -/
theorem innerCutoff_iteratedDeriv_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ u : ℝ,
      ‖iteratedDeriv k (innerCutoff hφ hK s) u‖ ≤
        C * (annulusWidth hφ hK s)⁻¹ ^ k := by
  obtain ⟨C, hCpos, hC⟩ := smoothTransition_iteratedDeriv_bounded k
  refine ⟨C, hCpos, ?_⟩
  intro s u
  have hrew : innerCutoff hφ hK s =
      fun v => 1 - smoothStep (radius hφ hK (s + 1)) (radius hφ hK s) v := rfl
  rw [hrew, iteratedDeriv_const_sub hk, iteratedDeriv_neg, norm_neg]
  -- Use the profile constant directly, so the bound is uniform in `s`.
  rw [smoothStep_iteratedDeriv, norm_mul]
  have hw : 0 < radius hφ hK s - radius hφ hK (s + 1) :=
    annulusWidth_pos hφ hK s
  rw [Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hw]
  change (annulusWidth hφ hK s)⁻¹ ^ k *
      ‖iteratedDeriv k Real.smoothTransition
        ((u - radius hφ hK (s + 1)) /
          (radius hφ hK s - radius hφ hK (s + 1)))‖ ≤
        C * (annulusWidth hφ hK s)⁻¹ ^ k
  calc
    _ ≤ (annulusWidth hφ hK s)⁻¹ ^ k * C := by
      exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (inv_nonneg.mpr (annulusWidth_pos hφ hK s).le) k)
    _ = C * (annulusWidth hφ hK s)⁻¹ ^ k := by ring

/-- The transition annulus is at least half as wide as its outer radius. -/
theorem half_radius_le_annulusWidth
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    radius hφ hK s / 2 ≤ annulusWidth hφ hK s := by
  unfold annulusWidth
  linarith [radius_succ_le_half hφ hK s]

theorem annulusWidth_inv_le_two_radius_inv
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    (annulusWidth hφ hK s)⁻¹ ≤ 2 * (radius hφ hK s)⁻¹ := by
  have hr := radius_pos hφ hK s
  calc
    (annulusWidth hφ hK s)⁻¹ ≤ (radius hφ hK s / 2)⁻¹ :=
      (inv_le_inv₀ (annulusWidth_pos hφ hK s) (by positivity)).2
        (half_radius_le_annulusWidth hφ hK s)
    _ = 2 * (radius hφ hK s)⁻¹ := by
      field_simp

/-- Stage-uniform derivative scaling in the outer radius. -/
theorem innerCutoff_iteratedDeriv_radius_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ u : ℝ,
      ‖iteratedDeriv k (innerCutoff hφ hK s) u‖ ≤
        C * (2 * (radius hφ hK s)⁻¹) ^ k := by
  obtain ⟨C, hCpos, hC⟩ := innerCutoff_iteratedDeriv_bound hφ hK k hk
  refine ⟨C, hCpos, ?_⟩
  intro s u
  calc
    ‖iteratedDeriv k (innerCutoff hφ hK s) u‖ ≤
        C * (annulusWidth hφ hK s)⁻¹ ^ k := hC s u
    _ ≤ C * (2 * (radius hφ hK s)⁻¹) ^ k := by
      gcongr
      · exact inv_nonneg.mpr (annulusWidth_pos hφ hK s).le
      exact annulusWidth_inv_le_two_radius_inv hφ hK s

/-- Include order zero, using the cutoff's range `[0,1]`. -/
theorem innerCutoff_iteratedDeriv_radius_bound_all
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ u : ℝ,
      ‖iteratedDeriv k (innerCutoff hφ hK s) u‖ ≤
        C * (2 * (radius hφ hK s)⁻¹) ^ k := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by norm_num, ?_⟩
    intro s u
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (innerCutoff_nonneg hφ hK s u)]
    exact innerCutoff_le_one hφ hK s u
  · exact innerCutoff_iteratedDeriv_radius_bound hφ hK k (Nat.pos_of_ne_zero hk)

/-- A selected stage-uniform constant for the `k`th normal derivative. -/
def cutoffDerivativeConstant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) : ℝ :=
  Classical.choose (innerCutoff_iteratedDeriv_radius_bound_all hφ hK k)

theorem cutoffDerivativeConstant_pos
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    0 < cutoffDerivativeConstant hφ hK k :=
  (Classical.choose_spec (innerCutoff_iteratedDeriv_radius_bound_all hφ hK k)).1

theorem cutoffDerivativeConstant_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k s : ℕ) (u : ℝ) :
    ‖iteratedDeriv k (innerCutoff hφ hK s) u‖ ≤
      cutoffDerivativeConstant hφ hK k *
        (2 * (radius hφ hK s)⁻¹) ^ k :=
  (Classical.choose_spec
    (innerCutoff_iteratedDeriv_radius_bound_all hφ hK k)).2 s u

end SteklovLean.ConformalFermiAnnulusDerivative

/-- info: 'SteklovLean.ConformalFermiAnnulusDerivative.smoothTransition_iteratedDeriv_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAnnulusDerivative.smoothTransition_iteratedDeriv_bounded

/-- info: 'SteklovLean.ConformalFermiAnnulusDerivative.smoothStep_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAnnulusDerivative.smoothStep_iteratedDeriv

/-- info: 'SteklovLean.ConformalFermiAnnulusDerivative.innerCutoff_iteratedDeriv_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAnnulusDerivative.innerCutoff_iteratedDeriv_radius_bound
