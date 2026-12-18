module

public import SteklovLean.RegularEndFluxMetricError
public import SteklovLean.CatenoidCutFlux

@[expose] public section

/-! # The six displayed asymptotic terms in the physical radius
The coefficient space is used only to record the six supplied numbers. These
functions are the head of an expansion, not a substitute harmonic carrier.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SteklovLean.RegularEndAsymptoticHead
open EndAsymptoticData

def growing (c : OneEndData) (θ : ℝ) : ℝ := c.1 1 * Real.cos θ + c.1 2 * Real.sin θ

def decaying (c : OneEndData) (θ : ℝ) : ℝ := c.2 1 * Real.cos θ + c.2 2 * Real.sin θ

/-- The paper's six terms, with the original physical radial coordinate. -/
def value (c : OneEndData) (r θ : ℝ) : ℝ :=
  c.2 0 + c.1 0 * Real.log r + r * growing c θ + decaying c θ / r

/-- The radial derivative of the displayed terms. -/
def radial (c : OneEndData) (r θ : ℝ) : ℝ :=
  c.1 0 / r + growing c θ - decaying c θ / r ^ 2

/-- The angular derivative of the displayed terms. -/
def angular (c : OneEndData) (r θ : ℝ) : ℝ :=
  r * (-(c.1 1 * Real.sin θ) + c.1 2 * Real.cos θ) +
    (-(c.2 1 * Real.sin θ) + c.2 2 * Real.cos θ) / r

/-- A uniform bound depending only on the six coefficients. -/
def coefficientSize (c : OneEndData) : ℝ :=
  |c.2 0| + |c.1 0| + (|c.1 1| + |c.1 2|) + (|c.2 1| + |c.2 2|)

theorem coefficientSize_nonneg (c : OneEndData) : 0 ≤ coefficientSize c := by
  unfold coefficientSize
  positivity

/-- The displayed radial expression is the actual derivative of the head. -/
theorem hasDerivAt_value_radial (c : OneEndData) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    HasDerivAt (fun s ↦ value c s θ) (radial c r θ) r := by
  have h := (((hasDerivAt_const r (c.2 0)).add
    ((Real.hasDerivAt_log hr.ne').const_mul (c.1 0))).add
    ((hasDerivAt_id r).mul_const (growing c θ))).add
    ((hasDerivAt_const r (decaying c θ)).div (hasDerivAt_id r) hr.ne')
  convert h using 1 <;> first | rfl | (simp [radial]; ring)

/-- The displayed angular expression is the actual derivative of the head. -/
theorem hasDerivAt_value_angular (c : OneEndData) (r θ : ℝ) :
    HasDerivAt (value c r) (angular c r θ) θ := by
  have hg := ((Real.hasDerivAt_cos θ).const_mul (c.1 1)).add
    ((Real.hasDerivAt_sin θ).const_mul (c.1 2))
  have hd := ((Real.hasDerivAt_cos θ).const_mul (c.2 1)).add
    ((Real.hasDerivAt_sin θ).const_mul (c.2 2))
  have h := ((hasDerivAt_const θ (c.2 0 + c.1 0 * Real.log r)).add
    (hg.const_mul r)).add (hd.div_const r)
  convert h using 1 <;> first | rfl | simp [angular]

private theorem trig_bound (a b θ : ℝ) :
    |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ,
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg a),
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg b)]

private theorem trig_derivative_bound (a b θ : ℝ) :
    |-(a * Real.sin θ) + b * Real.cos θ| ≤ |a| + |b| := by
  have h := trig_bound b (-a) θ
  simpa [abs_neg, add_comm, neg_mul] using h

/-- Uniform head and derivative bounds, including the small parts after the
leading growing term is removed. -/
theorem head_bounds (c : OneEndData) {r : ℝ} (hr : 1 ≤ r) (hlog : 1 ≤ Real.log r) (θ : ℝ) :
    |growing c θ| ≤ coefficientSize c ∧
      |value c r θ| ≤ coefficientSize c * r ∧
      |radial c r θ| ≤ coefficientSize c ∧
      |angular c r θ| ≤ coefficientSize c * r ∧
      |value c r θ - r * growing c θ| ≤ coefficientSize c * Real.log r ∧
      |radial c r θ - growing c θ| ≤ coefficientSize c / r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hl₀ : 0 ≤ Real.log r := by linarith
  have hle : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr₀).trans (by linarith)
  have hg := trig_bound (c.1 1) (c.1 2) θ
  have hd := trig_bound (c.2 1) (c.2 2) θ
  have hga := trig_derivative_bound (c.1 1) (c.1 2) θ
  have hda := trig_derivative_bound (c.2 1) (c.2 2) θ
  change |growing c θ| ≤ _ at hg
  change |decaying c θ| ≤ _ at hd
  have hsq : 1 ≤ r ^ 2 := by nlinarith
  have hrd : r ≤ r ^ 2 := by nlinarith
  have hgC : |growing c θ| ≤ coefficientSize c := by
    dsimp only [coefficientSize]
    linarith [abs_nonneg (c.2 0), abs_nonneg (c.1 0), abs_nonneg (c.2 1), abs_nonneg (c.2 2)]
  have hddiv : |decaying c θ| / r ≤ |c.2 1| + |c.2 2| := by
    exact (div_le_div_of_nonneg_right hd hr₀.le).trans
      (div_le_self (by positivity) hr)
  have hddivsq : |decaying c θ| / r ^ 2 ≤ |c.2 1| + |c.2 2| := by
    exact (div_le_div_of_nonneg_right hd (by positivity)).trans
      (div_le_self (by positivity) hsq)
  have hv : |value c r θ| ≤ coefficientSize c * r := by
    unfold value
    calc
      _ ≤ |c.2 0| + |c.1 0| * Real.log r + r * |growing c θ| + |decaying c θ| / r := by
        have h := abs_add_le (c.2 0 + c.1 0 * Real.log r + r * growing c θ) (decaying c θ / r)
        have h₂ := abs_add_le (c.2 0 + c.1 0 * Real.log r) (r * growing c θ)
        have h₃ := abs_add_le (c.2 0) (c.1 0 * Real.log r)
        simp only [abs_mul, abs_div, abs_of_pos hr₀, abs_of_nonneg hl₀] at h h₂ h₃
        linarith
      _ ≤ |c.2 0| * r + |c.1 0| * r + r * (|c.1 1| + |c.1 2|) +
          (|c.2 1| + |c.2 2|) * r := by
        exact add_le_add (add_le_add
          (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hr)
            (mul_le_mul_of_nonneg_left hle (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hg hr₀.le))
          (hddiv.trans (le_mul_of_one_le_right (by positivity) hr))
      _ = _ := by unfold coefficientSize; ring
  have hrb : |radial c r θ| ≤ coefficientSize c := by
    unfold radial
    calc
      _ ≤ |c.1 0| / r + |growing c θ| + |decaying c θ| / r ^ 2 := by
        have h := abs_sub (c.1 0 / r + growing c θ) (decaying c θ / r ^ 2)
        have h₂ := abs_add_le (c.1 0 / r) (growing c θ)
        simp only [abs_div, abs_pow, abs_of_pos hr₀] at h h₂
        linarith
      _ ≤ |c.1 0| + (|c.1 1| + |c.1 2|) + (|c.2 1| + |c.2 2|) := by
        exact add_le_add (add_le_add (div_le_self (abs_nonneg _) hr) hg) hddivsq
      _ ≤ _ := by unfold coefficientSize; linarith [abs_nonneg (c.2 0)]
  have hab : |angular c r θ| ≤ coefficientSize c * r := by
    unfold angular
    calc
      _ ≤ r * |-(c.1 1 * Real.sin θ) + c.1 2 * Real.cos θ| +
          |-(c.2 1 * Real.sin θ) + c.2 2 * Real.cos θ| / r := by
        simpa only [abs_mul, abs_div, abs_of_pos hr₀] using
          abs_add_le (r * (-(c.1 1 * Real.sin θ) + c.1 2 * Real.cos θ))
            ((-(c.2 1 * Real.sin θ) + c.2 2 * Real.cos θ) / r)
      _ ≤ r * (|c.1 1| + |c.1 2|) + (|c.2 1| + |c.2 2|) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hga hr₀.le)
          ((div_le_div_of_nonneg_right hda hr₀.le).trans (div_le_self (by positivity) hr))
      _ ≤ coefficientSize c * r := by
        dsimp only [coefficientSize]
        nlinarith [mul_nonneg (abs_nonneg (c.2 0)) hr₀.le,
          mul_nonneg (abs_nonneg (c.1 0)) hr₀.le,
          mul_le_mul_of_nonneg_left hr (show 0 ≤ |c.2 1| + |c.2 2| by positivity)]
  have hvs : |value c r θ - r * growing c θ| ≤ coefficientSize c * Real.log r := by
    have he : value c r θ - r * growing c θ = c.2 0 + c.1 0 * Real.log r + decaying c θ / r := by
      unfold value
      ring
    rw [he]
    calc
      _ ≤ |c.2 0| + |c.1 0| * Real.log r + |decaying c θ| / r := by
        have h := abs_add_le (c.2 0 + c.1 0 * Real.log r) (decaying c θ / r)
        have h₂ := abs_add_le (c.2 0) (c.1 0 * Real.log r)
        simp only [abs_mul, abs_div, abs_of_pos hr₀, abs_of_nonneg hl₀] at h h₂
        linarith
      _ ≤ coefficientSize c * Real.log r := by
        unfold coefficientSize
        nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg (c.2 0)),
          mul_le_mul_of_nonneg_left hlog (show 0 ≤ |c.2 1| + |c.2 2| by positivity),
          mul_nonneg (show 0 ≤ |c.1 1| + |c.1 2| by positivity) hl₀]
  have hrs : |radial c r θ - growing c θ| ≤ coefficientSize c / r := by
    have he : radial c r θ - growing c θ = c.1 0 / r - decaying c θ / r ^ 2 := by
      unfold radial
      ring
    rw [he]
    calc
      _ ≤ |c.1 0| / r + |decaying c θ| / r ^ 2 := by
        have h := abs_sub (c.1 0 / r) (decaying c θ / r ^ 2)
        rw [abs_div, abs_div, abs_of_pos hr₀, abs_of_pos (sq_pos_of_pos hr₀)] at h
        exact h
      _ ≤ |c.1 0| / r + (|c.2 1| + |c.2 2|) / r := by
        exact add_le_add (le_refl _) ((div_le_div_of_nonneg_right hd (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hr₀ hrd))
      _ ≤ coefficientSize c / r := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hr₀.le
        unfold coefficientSize
        linarith [abs_nonneg (c.2 0), abs_nonneg (c.1 1), abs_nonneg (c.1 2)]
  exact ⟨hgC, hv, hrb, hab, hvs, hrs⟩

/-- Exact integration of the six displayed terms in the physical radius.
Only the elementary head-field integral is reused; no conformality of an
original graph chart or completeness of a mode carrier is invoked. -/
theorem integral_radial_heads (c d : OneEndData) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      r * (value d r θ * radial c r θ - value c r θ * radial d r θ)) = omega c d := by
  have hv (c : OneEndData) (θ : ℝ) : value c r θ =
      CatenoidCutFlux.headField (c.2 0) (c.1 0) (c.1 1) (c.2 1) (c.1 2) (c.2 2)
        (Real.log r) θ := by
    simp only [value, growing, decaying, CatenoidCutFlux.headField, Real.exp_neg, Real.exp_log hr]
    ring
  have hd (c : OneEndData) (θ : ℝ) : r * radial c r θ =
      deriv (fun s ↦ CatenoidCutFlux.headField (c.2 0) (c.1 0) (c.1 1) (c.2 1) (c.1 2) (c.2 2) s θ)
        (Real.log r) := by
    rw [CatenoidCutFlux.deriv_headField_σ]
    simp only [radial, growing, decaying, Real.exp_neg, Real.exp_log hr]
    field_simp
    ring
  have hc (c : OneEndData) : ofPaperCoeffs (c.2 0) (c.1 0) (c.1 1) (c.2 1) (c.1 2) (c.2 2) = c := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  calc
    _ = CatenoidCutFlux.catenoidCutFlux
        (CatenoidCutFlux.headField (c.2 0) (c.1 0) (c.1 1) (c.2 1) (c.1 2) (c.2 2))
        (CatenoidCutFlux.headField (d.2 0) (d.1 0) (d.1 1) (d.2 1) (d.1 2) (d.2 2)) (Real.log r) := by
      unfold CatenoidCutFlux.catenoidCutFlux
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [← hv c θ, ← hv d θ, ← hd c θ, ← hd d θ]
      ring
    _ = _ := by rw [CatenoidCutFlux.catenoidCutFlux_headField_eq, hc c, hc d]

end SteklovLean.RegularEndAsymptoticHead

/-- info: 'SteklovLean.RegularEndAsymptoticHead.growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.growing

/-- info: 'SteklovLean.RegularEndAsymptoticHead.decaying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.decaying

/-- info: 'SteklovLean.RegularEndAsymptoticHead.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.value

/-- info: 'SteklovLean.RegularEndAsymptoticHead.radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.radial

/-- info: 'SteklovLean.RegularEndAsymptoticHead.angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.angular

/-- info: 'SteklovLean.RegularEndAsymptoticHead.coefficientSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.coefficientSize

/-- info: 'SteklovLean.RegularEndAsymptoticHead.coefficientSize_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.coefficientSize_nonneg

/-- info: 'SteklovLean.RegularEndAsymptoticHead.hasDerivAt_value_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.hasDerivAt_value_radial

/-- info: 'SteklovLean.RegularEndAsymptoticHead.hasDerivAt_value_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.hasDerivAt_value_angular

/-- info: 'SteklovLean.RegularEndAsymptoticHead.head_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.head_bounds

/-- info: 'SteklovLean.RegularEndAsymptoticHead.integral_radial_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticHead.integral_radial_heads
