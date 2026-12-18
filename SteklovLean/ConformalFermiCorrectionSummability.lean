module

public import SteklovLean.ConformalFermiStageCorrection

@[expose] public section

/-!
# Summable bounds for the shrinking Fermi corrections

The high normal power in each finite-reflection difference compensates for
every inverse-radius factor introduced by differentiating the annular
cutoff. The resulting bound is geometric in the stage index for each fixed
derivative order.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiCorrectionSummability

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales
open ConformalFermiAnnulusDerivative
open ConformalFermiAnnulusCutoff
open ConformalFermiStageCorrection
open ConformalFermiStageNormalJet
open SmoothHalfLineReflectionMoments

theorem scaled_power_le_radius
    {r u : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (hur : u ≤ r) {i s : ℕ} (hi : i ≤ s) :
    (2 * r⁻¹) ^ i * u ^ (s + 1) ≤ 2 ^ i * r := by
  have hpow : u ^ (s + 1) ≤ r ^ (s + 1) := by gcongr
  have hexp : i + (s + 1 - i) = s + 1 := by omega
  have hrest : 1 ≤ s + 1 - i := by omega
  calc
    (2 * r⁻¹) ^ i * u ^ (s + 1) ≤ (2 * r⁻¹) ^ i * r ^ (s + 1) := by
      gcongr
    _ = 2 ^ i * r ^ (s + 1 - i) := by
      conv_lhs => arg 2; rw [← hexp]
      rw [pow_add, mul_pow]
      calc
        (2 ^ i * (r⁻¹) ^ i) * (r ^ i * r ^ (s + 1 - i)) =
            2 ^ i * ((r⁻¹) ^ i * r ^ i) * r ^ (s + 1 - i) := by ring
        _ = 2 ^ i * r ^ (s + 1 - i) := by
          simp [hr.ne']
    _ ≤ 2 ^ i * r := by
      gcongr
      simpa only [pow_one] using
        (pow_le_pow_of_le_one hr.le hr1 hrest : r ^ (s + 1 - i) ≤ r ^ 1)

/-- A finite constant collecting all Leibniz coefficients at a fixed
derivative order. It is independent of the stage. -/
def correctionJetConstant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ‖(k.choose i : ℝ)‖ * cutoffDerivativeConstant hφ hK i * 2 ^ i

theorem correctionJetConstant_nonneg
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    0 ≤ correctionJetConstant hφ hK k := by
  unfold correctionJetConstant
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (cutoffDerivativeConstant_pos hφ hK i).le)
    (by positivity)

/-- Every fixed normal-jet order is bounded by a stage-independent
constant times the geometric factor `2^(-s-1) r_s`. -/
theorem correction_normalJet_geometric_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (hk : k ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
      correctionJetConstant hφ hK k *
        ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
  have hr : 0 < radius hφ hK s := radius_pos hφ hK s
  have hr1 : radius hφ hK s ≤ 1 :=
    (radius_geometric hφ hK s).trans
      (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  calc
    ‖iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
        ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℝ)‖ *
            (cutoffDerivativeConstant hφ hK i *
              (2 * (radius hφ hK s)⁻¹) ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) :=
      correction_normalJet_bound hφ hK s k hk hu hθ
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (‖(k.choose i : ℝ)‖ * cutoffDerivativeConstant hφ hK i * 2 ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ s := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
      have hs := scaled_power_le_radius hr hr1 hu.1 hu.2 hik
      calc
        ‖(k.choose i : ℝ)‖ *
            (cutoffDerivativeConstant hφ hK i *
              (2 * (radius hφ hK s)⁻¹) ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) =
          (‖(k.choose i : ℝ)‖ * cutoffDerivativeConstant hφ hK i *
            (1 / 2 : ℝ) ^ (s + 1)) *
            ((2 * (radius hφ hK s)⁻¹) ^ i * u ^ (s + 1)) := by ring
        _ ≤ (‖(k.choose i : ℝ)‖ * cutoffDerivativeConstant hφ hK i *
            (1 / 2 : ℝ) ^ (s + 1)) * (2 ^ i * radius hφ hK s) :=
          mul_le_mul_of_nonneg_left hs (by positivity [cutoffDerivativeConstant_pos hφ hK i])
        _ = (‖(k.choose i : ℝ)‖ * cutoffDerivativeConstant hφ hK i * 2 ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by ring
    _ = correctionJetConstant hφ hK k *
          ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
      rw [correctionJetConstant, Finset.sum_mul]

theorem correction_normalJet_uniform_geometric_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (hk : k ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
      correctionJetConstant hφ hK k * (1 / 2 : ℝ) ^ (s + 1) := by
  calc
    _ ≤ correctionJetConstant hφ hK k *
        ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) :=
      correction_normalJet_geometric_bound hφ hK s k hk hu hθ
    _ ≤ correctionJetConstant hφ hK k * (1 / 2 : ℝ) ^ (s + 1) := by
      have hr1 : radius hφ hK s ≤ 1 :=
        (radius_geometric hφ hK s).trans
          (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr1
          (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (s + 1)))
        (correctionJetConstant_nonneg hφ hK k)
      simpa using h

/-- The uniform majorant for any fixed normal-jet order is summable over
the stage index. -/
theorem summable_correction_normalJet_majorant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    Summable (fun s : ℕ =>
      correctionJetConstant hφ hK k * (1 / 2 : ℝ) ^ (s + 1)) := by
  have hgeom : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hgeom.mul_left (correctionJetConstant hφ hK k * (1 / 2 : ℝ))
  apply h.congr
  intro s
  simp only [pow_succ]
  ring

theorem correction_normalJet_zero_outside
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (θ : ℝ)
    {u : ℝ} (hu : radius hφ hK s < u) :
    iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u = 0 := by
  have hlocal : (fun v : ℝ => correction hφ hK s (v, θ)) =ᶠ[𝓝 u]
      fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    simp [correction, innerCutoff_zero hφ hK s hv.le]
  rw [hlocal.iteratedDeriv_eq k]
  simp

/-- Uniform geometric control over the whole nonnegative new side. -/
theorem correction_normalJet_uniform_nonneg_side
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s k : ℕ) (hk : k ≤ s)
    {u θ : ℝ} (hu : 0 ≤ u) (hθ : θ ∈ K) :
    ‖iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
      correctionJetConstant hφ hK k * (1 / 2 : ℝ) ^ (s + 1) := by
  rcases le_total u (radius hφ hK s) with hle | hgt
  · exact correction_normalJet_uniform_geometric_bound hφ hK s k hk
      ⟨hu, hle⟩ hθ
  · by_cases heq : u = radius hφ hK s
    · subst u
      exact correction_normalJet_uniform_geometric_bound hφ hK s k hk
        ⟨(radius_pos hφ hK s).le, le_rfl⟩ hθ
    · have hstrict : radius hφ hK s < u := lt_of_le_of_ne hgt (Ne.symm heq)
      rw [correction_normalJet_zero_outside hφ hK s k θ hstrict, norm_zero]
      exact mul_nonneg (correctionJetConstant_nonneg hφ hK k) (by positivity)

/-- For every fixed normal derivative order and every point on the new
side, the series of actual correction derivatives converges absolutely.
The comparison estimate is uniform in the angular variable over `K`. -/
theorem summable_correction_normalJet
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ)
    {u θ : ℝ} (hu : 0 ≤ u) (hθ : θ ∈ K) :
    Summable (fun s : ℕ =>
      iteratedDeriv k (fun v : ℝ => correction hφ hK s (v, θ)) u) := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_correction_normalJet_majorant hφ hK k)
  filter_upwards [eventually_ge_atTop k] with s hs
  exact correction_normalJet_uniform_nonneg_side hφ hK s k hs hu hθ

/-- One coherent diagonal candidate, based on the first finite reflection
plus the convergent corrections from all subsequent stages. -/
def diagonalExtension
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (p : Plane) : ℝ :=
  joinedProduct (reflectionOrder 0) φ p +
    ∑' s : ℕ, correction hφ hK s p

theorem stageDifference_old (s : ℕ) (φ : Plane → ℝ)
    {p : Plane} (hp : p.1 ≤ 0) : stageDifference s φ p = 0 := by
  simp [stageDifference, joinedProduct_old _ φ hp]

theorem correction_old
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ)
    {p : Plane} (hp : p.1 ≤ 0) : correction hφ hK s p = 0 := by
  simp [correction, stageDifference_old s φ hp]

/-- The single diagonal candidate agrees exactly with the supplied
function throughout the old closed half-plane. -/
theorem diagonalExtension_old
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {p : Plane} (hp : p.1 ≤ 0) : diagonalExtension hφ hK p = φ p := by
  have hcorr (s : ℕ) : correction hφ hK s p = 0 :=
    correction_old hφ hK s hp
  simp [diagonalExtension, joinedProduct_old _ φ hp, hcorr]

theorem correction_summable_new
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {u θ : ℝ} (hu : 0 ≤ u) (hθ : θ ∈ K) :
    Summable (fun s : ℕ => correction hφ hK s (u, θ)) := by
  simpa only [iteratedDeriv_zero] using
    (summable_correction_normalJet hφ hK 0 hu hθ)

end SteklovLean.ConformalFermiCorrectionSummability

/-- info: 'SteklovLean.ConformalFermiCorrectionSummability.correction_normalJet_geometric_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiCorrectionSummability.correction_normalJet_geometric_bound

/-- info: 'SteklovLean.ConformalFermiCorrectionSummability.summable_correction_normalJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiCorrectionSummability.summable_correction_normalJet

/-- info: 'SteklovLean.ConformalFermiCorrectionSummability.diagonalExtension_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiCorrectionSummability.diagonalExtension_old
