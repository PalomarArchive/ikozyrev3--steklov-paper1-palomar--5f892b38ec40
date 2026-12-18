module

public import SteklovLean.TranslatedRectangleIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory
namespace SteklovLean.PlaneDifferenceIntegration

local instance : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant)

/-- Signed directional difference quotient in the coordinates of the weak equation. -/
def quotient (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) : ℝ :=
  (u (x + h • v) - u x) / h

/-- A finite difference of an L2 function is L2 for each fixed step. -/
theorem memLp {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 volume) (v : ℝ × ℝ) (h : ℝ) :
    MemLp (quotient u v h) 2 volume := by
  change MemLp (fun x ↦ (u (x + h • v) - u x) / h) 2 volume
  simpa only [div_eq_mul_inv, mul_comm, Pi.sub_apply, Function.comp_apply] using
    (((hu.comp_measurePreserving (measurePreserving_add_right volume (h • v))).sub hu).const_mul h⁻¹)

/-- Translation transfers from one factor to the other with the opposite shift. -/
theorem shift_pairing (u w : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    (∫ x, u (x + a) * w x) = ∫ x, u x * w (x - a) := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun x ↦ u x * w (x - a)) a)

/-- Discrete integration by parts for genuine L2 functions, with integrable pairings. -/
theorem integration_by_parts {u w : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (v : ℝ × ℝ) (h : ℝ) :
    Integrable (fun x ↦ quotient u v h x * w x) volume ∧
    Integrable (fun x ↦ u x * quotient w v (-h) x) volume ∧
    (∫ x, quotient u v h x * w x) = -(∫ x, u x * quotient w v (-h) x) := by
  refine ⟨(memLp hu v h).integrable_mul hw, hu.integrable_mul (memLp hw v (-h)), ?_⟩
  have h1 := (hu.comp_measurePreserving (measurePreserving_add_right volume (h • v))).integrable_mul hw
  have h0 := hu.integrable_mul hw
  have h2 := hu.integrable_mul (hw.comp_measurePreserving (measurePreserving_add_right volume (-(h • v))))
  change Integrable (fun x ↦ u (x + h • v) * w x) volume at h1
  change Integrable (fun x ↦ u x * w x) volume at h0
  change Integrable (fun x ↦ u x * w (x + -(h • v))) volume at h2
  simp only [quotient, neg_smul]
  simp_rw [show ∀ a b c : ℝ, (a - b) / h * c = (a * c - b * c) / h by intros; ring,
    show ∀ a b c : ℝ, a * ((b - c) / (-h)) = -( (a * b - a * c) / h) by intros; ring]
  rw [integral_div, integral_sub h1 h0, integral_neg, neg_neg, integral_div, integral_sub h2 h0]
  rw [shift_pairing]
  simp only [sub_eq_add_neg]

/-- The coefficient error and the differentiated unknown are separated exactly. -/
theorem product_rule (a u : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) :
    quotient (fun y ↦ a y * u y) v h x =
      a (x + h • v) * quotient u v h x + quotient a v h x * u x := by
  unfold quotient
  ring

end SteklovLean.PlaneDifferenceIntegration

/-- info: 'SteklovLean.PlaneDifferenceIntegration.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceIntegration.memLp

/-- info: 'SteklovLean.PlaneDifferenceIntegration.shift_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceIntegration.shift_pairing

/-- info: 'SteklovLean.PlaneDifferenceIntegration.integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceIntegration.integration_by_parts

/-- info: 'SteklovLean.PlaneDifferenceIntegration.product_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceIntegration.product_rule
