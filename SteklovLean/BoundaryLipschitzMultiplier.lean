module

public import SteklovLean.BoundaryGagliardoRecognition

@[expose] public section

/-!
# Actual H¹/² products with Lipschitz coefficients

The product is first formed in genuine circle L². Its singular difference
kernel is bounded by the original kernel and an integrable L² term. Fourier
H¹/² regularity then follows from the reverse Gagliardo criterion.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryLipschitzMultiplier

open CircleFourierL2 BoundaryCircle.Gagliardo BoundaryGagliardoRecognition

/-- The actual half-order difference integrand in translation coordinates. -/
def halfIntegrand (g : AddCircle boundaryPeriod → ℂ)
    (p : AddCircle boundaryPeriod × AddCircle boundaryPeriod) : ℝ :=
  ‖g p.1 - g (p.1 + p.2)‖ ^ 2 / ‖p.2‖ ^ 2

theorem halfIntegrand_congr_ae {g h : AddCircle boundaryPeriod → ℂ}
    (he : g =ᵐ[AddCircle.haarAddCircle] h) :
    halfIntegrand g =ᵐ[AddCircle.haarAddCircle.prod AddCircle.haarAddCircle]
      halfIntegrand h := by
  have hfst : (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod ↦ g p.1)
      =ᵐ[AddCircle.haarAddCircle.prod AddCircle.haarAddCircle] fun p ↦ h p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp he
  have hadd := (measurePreserving_snd.comp
    (measurePreserving_prod_add AddCircle.haarAddCircle AddCircle.haarAddCircle)).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [hfst, hadd] with p hp hq
  simp only [halfIntegrand, comp_apply] at hp hq ⊢
  rw [hp, hq]

theorem halfIntegrand_aestronglyMeasurable (g : BoundaryLp) :
    AEStronglyMeasurable (halfIntegrand g)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have H := gagliardo_integrand_aestronglyMeasurable (s := 1 / 2) g
  simp only [uncurry_def, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num,
    Real.rpow_two] at H
  exact H

theorem integrable_halfIntegrand_iff (g : BoundaryLp) :
    Integrable (halfIntegrand g) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) ↔
      Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2 := by
  have H := integrable_iff_summable_sobolev (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) g
  simp only [uncurry_def, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num,
    Real.rpow_two] at H
  exact H

/-- The double-integral definition is exactly the integral of the translation
kernel when that kernel is integrable. -/
theorem gagliardoSq_half_eq_integral (g : BoundaryLp)
    (hE : Integrable (halfIntegrand g) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    gagliardoSq (1 / 2) g = ∫ p, halfIntegrand g p
      ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  rw [integral_prod _ hE]
  simp only [gagliardoSq, halfIntegrand,
    show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_add_left_eq_self
    (fun y ↦ ‖(g : AddCircle boundaryPeriod → ℂ) x - g y‖ ^ 2 / ‖x - y‖ ^ 2) x]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [show x - (x + z) = -z by abel, norm_neg]

theorem product_memLp {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp) :
    MemLp (fun x ↦ m x * g x) 2 AddCircle.haarAddCircle := by
  apply (Lp.memLp g).of_le_mul (c := B)
    (hm.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
  filter_upwards [] with x
  change ‖m x * g x‖ ≤ B * ‖g x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- Literal pointwise multiplication, installed as a class in actual L². -/
def product {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp) : BoundaryLp :=
  (product_memLp hm hB g).toLp (fun x ↦ m x * g x)

theorem product_coe_ae {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0} (hm : LipschitzWith L m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp) :
    (product hm hB g : AddCircle boundaryPeriod → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ m x * g x := (product_memLp hm hB g).coeFn_toLp

/-- The Lipschitz difference cancels the half-order singular denominator.
Only one derivative's worth of coefficient control is needed. -/
theorem halfIntegrand_product_le {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B)
    (g : AddCircle boundaryPeriod → ℂ) (p : AddCircle boundaryPeriod × AddCircle boundaryPeriod) :
    halfIntegrand (fun x ↦ m x * g x) p ≤
      2 * B ^ 2 * halfIntegrand g p + 2 * (L : ℝ) ^ 2 * ‖g (p.1 + p.2)‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg (m 0)).trans (hB 0)
  have hdiff : ‖m p.1 - m (p.1 + p.2)‖ ≤ (L : ℝ) * ‖p.2‖ := by
    simpa only [dist_eq_norm, show p.1 - (p.1 + p.2) = -p.2 by abel, norm_neg] using
      hm.dist_le_mul p.1 (p.1 + p.2)
  have hn : ‖m p.1 * g p.1 - m (p.1 + p.2) * g (p.1 + p.2)‖ ≤
      B * ‖g p.1 - g (p.1 + p.2)‖ + (L : ℝ) * ‖p.2‖ * ‖g (p.1 + p.2)‖ := by
    calc
      _ = ‖m p.1 * (g p.1 - g (p.1 + p.2)) +
          (m p.1 - m (p.1 + p.2)) * g (p.1 + p.2)‖ := by congr 1; ring
      _ ≤ ‖m p.1 * (g p.1 - g (p.1 + p.2))‖ +
          ‖(m p.1 - m (p.1 + p.2)) * g (p.1 + p.2)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hB p.1) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  have hsq : ‖m p.1 * g p.1 - m (p.1 + p.2) * g (p.1 + p.2)‖ ^ 2 ≤
      2 * B ^ 2 * ‖g p.1 - g (p.1 + p.2)‖ ^ 2 +
      2 * (L : ℝ) ^ 2 * ‖p.2‖ ^ 2 * ‖g (p.1 + p.2)‖ ^ 2 := by
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (B * ‖g p.1 - g (p.1 + p.2)‖ -
      (L : ℝ) * ‖p.2‖ * ‖g (p.1 + p.2)‖)]
  by_cases hz : p.2 = 0
  · simp only [halfIntegrand, hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      div_zero, mul_zero, zero_add]
    positivity
  · have hd : ‖p.2‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    calc
      _ ≤ (2 * B ^ 2 * ‖g p.1 - g (p.1 + p.2)‖ ^ 2 +
          2 * (L : ℝ) ^ 2 * ‖p.2‖ ^ 2 * ‖g (p.1 + p.2)‖ ^ 2) / ‖p.2‖ ^ 2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by dsimp only [halfIntegrand]; field_simp

/-- The actual product has an integrable H¹/² difference kernel. -/
theorem product_halfIntegrand_integrable {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp)
    (hE : Integrable (halfIntegrand g) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    Integrable (halfIntegrand (product hm hB g))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hshift : Integrable (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod ↦
      ‖g (p.1 + p.2)‖ ^ 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    exact (measurePreserving_snd.comp
      (measurePreserving_prod_add AddCircle.haarAddCircle AddCircle.haarAddCircle)).integrable_comp_of_integrable
        (Lp.memLp g).norm.integrable_sq
  have hmajor := (hE.const_mul (2 * B ^ 2)).add (hshift.const_mul (2 * (L : ℝ) ^ 2))
  apply hmajor.mono' (halfIntegrand_aestronglyMeasurable _)
  filter_upwards [halfIntegrand_congr_ae (product_coe_ae hm hB g)] with p hp
  rw [hp, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [halfIntegrand]; positivity)]
  exact halfIntegrand_product_le hm hB g p

/-- Fourier H¹/² regularity of the product is derived from the actual integral
estimate. No fractional regularity of the product is an assumption. -/
theorem product_summable_half {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp)
    (hs : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (product hm hB g) n‖ ^ 2 :=
  (integrable_halfIntegrand_iff _).mp
    (product_halfIntegrand_integrable hm hB g ((integrable_halfIntegrand_iff g).mpr hs))

theorem product_l2_energy_le {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp) :
    (∫ x, ‖product hm hB g x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      B ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← integral_const_mul]
  apply integral_mono_ae (Lp.memLp _).norm.integrable_sq
    ((Lp.memLp g).norm.integrable_sq.const_mul _)
  filter_upwards [product_coe_ae hm hB g] with x hx
  rw [hx, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)

/-- The singular product energy is controlled by the original energy and L²
norm, with explicit dependence on the coefficient bound and Lipschitz constant. -/
theorem product_gagliardo_energy_le {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g : BoundaryLp)
    (hE : Integrable (halfIntegrand g) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    gagliardoSq (1 / 2) (product hm hB g) ≤ 2 * B ^ 2 * gagliardoSq (1 / 2) g +
      2 * (L : ℝ) ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hshift : Integrable (fun p : AddCircle boundaryPeriod × AddCircle boundaryPeriod ↦
      ‖g (p.1 + p.2)‖ ^ 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    exact (measurePreserving_snd.comp
      (measurePreserving_prod_add AddCircle.haarAddCircle AddCircle.haarAddCircle)).integrable_comp_of_integrable
        (Lp.memLp g).norm.integrable_sq
  have hshift_eq : (∫ p : AddCircle boundaryPeriod × AddCircle boundaryPeriod,
      ‖g (p.1 + p.2)‖ ^ 2 ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) =
      ∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [integral_prod _ hshift]
    dsimp only
    have hi (x : AddCircle boundaryPeriod) :
        (∫ y, ‖g (x + y)‖ ^ 2 ∂AddCircle.haarAddCircle) =
          ∫ y, ‖g y‖ ^ 2 ∂AddCircle.haarAddCircle :=
      integral_add_left_eq_self (fun y ↦ ‖g y‖ ^ 2) x
    simp_rw [hi]
    simp
  have hpE := product_halfIntegrand_integrable hm hB g hE
  rw [gagliardoSq_half_eq_integral _ hpE, gagliardoSq_half_eq_integral _ hE]
  calc
    _ ≤ ∫ p, (2 * B ^ 2 * halfIntegrand g p +
        2 * (L : ℝ) ^ 2 * ‖g (p.1 + p.2)‖ ^ 2)
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
      apply integral_mono_ae hpE ((hE.const_mul _).add (hshift.const_mul _))
      filter_upwards [halfIntegrand_congr_ae (product_coe_ae hm hB g)] with p hp
      rw [hp]
      exact halfIntegrand_product_le hm hB g p
    _ = _ := by
      rw [integral_add (hE.const_mul _) (hshift.const_mul _), integral_const_mul,
        integral_const_mul, hshift_eq]

/-- Uniform boundedness on the actual H¹/² Fourier energy. The constant is
chosen before the L² input, and the product's regularity has already been proved. -/
theorem exists_product_sobolev_energy_bound {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : BoundaryLp),
      (Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2) →
      (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (product hm hB g) n‖ ^ 2) ≤
      C * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2) := by
  obtain ⟨D, hD, hrev⟩ := exists_uniform_sobolev_energy_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨K, hK, hfwd⟩ := exists_uniform_gagliardo_energy_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨D * (B ^ 2 + 2 * (L : ℝ) ^ 2 + 2 * B ^ 2 * K), by positivity, fun g hs ↦ ?_⟩
  have hE := (integrable_halfIntegrand_iff g).mpr hs
  have hpE := product_halfIntegrand_integrable hm hB g hE
  have hpE' : Integrable
      (uncurry fun x z ↦ ‖(product hm hB g : AddCircle boundaryPeriod → ℂ) x -
        product hm hB g (x + z)‖ ^ 2 / ‖z‖ ^ (1 + 2 * (1 / 2 : ℝ)))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    simp only [uncurry_def, show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two]
    exact hpE
  have hL := l2_energy_le_sobolev (by norm_num : (0 : ℝ) ≤ 1 / 2) g hs
  have hG := hfwd g hs
  have hpL := product_l2_energy_le hm hB g
  have hpG := product_gagliardo_energy_le hm hB g hE
  apply (hrev (product hm hB g) hpE').trans
  calc
    _ ≤ D * (B ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle) +
        (2 * B ^ 2 * gagliardoSq (1 / 2) g +
          2 * (L : ℝ) ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpL hpG) hD.le
    _ ≤ D * (B ^ 2 * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2) +
        (2 * B ^ 2 * (K * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2)) +
          2 * (L : ℝ) ^ 2 * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff g n‖ ^ 2))) := by
      gcongr
    _ = _ := by ring

theorem product_add {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (g h : BoundaryLp) :
    product hm hB (g + h) = product hm hB g + product hm hB h := by
  apply Lp.ext
  filter_upwards [product_coe_ae hm hB (g + h), product_coe_ae hm hB g,
    product_coe_ae hm hB h, Lp.coeFn_add g h,
    Lp.coeFn_add (product hm hB g) (product hm hB h)] with x hp hg hh hgh hout
  simp only [Pi.add_apply] at hgh hout
  rw [hp, hout, hgh, hg, hh, mul_add]

theorem product_smul {m : AddCircle boundaryPeriod → ℂ} {L : ℝ≥0}
    (hm : LipschitzWith L m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (r : ℝ) (g : BoundaryLp) :
    product hm hB (r • g) = r • product hm hB g := by
  apply Lp.ext
  filter_upwards [product_coe_ae hm hB (r • g), product_coe_ae hm hB g,
    Lp.coeFn_smul r g, Lp.coeFn_smul r (product hm hB g)] with x hp hg hrg hout
  simp only [Pi.smul_apply] at hrg hout
  rw [hp, hout, hrg, hg]
  simp only [Complex.real_smul]
  ring

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.halfIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfIntegrand

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.halfIntegrand_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfIntegrand_congr_ae

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.halfIntegrand_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfIntegrand_aestronglyMeasurable

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.integrable_halfIntegrand_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_halfIntegrand_iff

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.gagliardoSq_half_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gagliardoSq_half_eq_integral

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_memLp

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_coe_ae

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.halfIntegrand_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfIntegrand_product_le

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_halfIntegrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_halfIntegrand_integrable

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_summable_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_summable_half

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_l2_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_l2_energy_le

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_gagliardo_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_gagliardo_energy_le

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.exists_product_sobolev_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_product_sobolev_energy_bound

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_add

/-- info: 'SteklovLean.BoundaryLipschitzMultiplier.product_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_smul

end SteklovLean.BoundaryLipschitzMultiplier
