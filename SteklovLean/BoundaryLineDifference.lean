module

public import SteklovLean.HalfSpaceDifferenceIntegration
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open MeasureTheory Function
namespace SteklovLean.BoundaryLineDifference

/-- Signed difference in the actual one-dimensional boundary parameter. -/
def difference (u : ℝ → ℝ) (a t : ℝ) : ℝ := (u (t + a) - u t) / a

/-- Each fixed difference is L2; no weak derivative is required. -/
theorem memLp {u : ℝ → ℝ} (hu : MemLp u 2 volume) (a : ℝ) :
    MemLp (difference u a) 2 volume := by
  change MemLp (fun t ↦ (u (t + a) - u t) / a) 2 volume
  simpa only [difference, div_eq_mul_inv, mul_comm, Pi.sub_apply, Function.comp_apply] using
    (((hu.comp_measurePreserving (measurePreserving_add_right volume a)).sub hu).const_mul a⁻¹)

/-- Translation of one factor gives the opposite translation of the other. -/
theorem shift_pairing (u w : ℝ → ℝ) (a : ℝ) :
    (∫ t, u (t + a) * w t) = ∫ t, u t * w (t - a) := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun t ↦ u t * w (t - a)) a)

/-- Discrete integration by parts on the boundary line for arbitrary L2
factors, with both products integrable and the signed convention explicit. -/
theorem integration_by_parts {u w : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (a : ℝ) :
    Integrable (fun t ↦ difference u a t * w t) volume ∧
    Integrable (fun t ↦ u t * difference w (-a) t) volume ∧
    (∫ t, difference u a t * w t) = -(∫ t, u t * difference w (-a) t) := by
  refine ⟨(memLp hu a).integrable_mul hw, hu.integrable_mul (memLp hw (-a)), ?_⟩
  have h1 := (hu.comp_measurePreserving (measurePreserving_add_right volume a)).integrable_mul hw
  have h0 := hu.integrable_mul hw
  have h2 := hu.integrable_mul (hw.comp_measurePreserving (measurePreserving_add_right volume (-a)))
  change Integrable (fun t ↦ u (t + a) * w t) volume at h1
  change Integrable (fun t ↦ u t * w t) volume at h0
  change Integrable (fun t ↦ u t * w (t + -a)) volume at h2
  simp only [difference]
  simp_rw [show ∀ b c d : ℝ, (b - c) / a * d = (b * d - c * d) / a by intros; ring,
    show ∀ b c d : ℝ, b * ((c - d) / (-a)) = -((b * c - b * d) / a) by intros; ring]
  rw [integral_div, integral_sub h1 h0, integral_neg, neg_neg, integral_div, integral_sub h2 h0]
  rw [shift_pairing]
  simp only [sub_eq_add_neg]

/-- Separate the positive shifted coefficient from its commutator. -/
theorem product_rule (b u : ℝ → ℝ) (a t : ℝ) :
    difference (fun s ↦ b s * u s) a t =
      b (t + a) * difference u a t + difference b a t * u t := by
  unfold difference
  ring

/-- The boundary value of a half-plane tangential difference is exactly
the line difference, for arbitrary functions and every signed step. -/
theorem boundary_reading (f : HalfSpaceW22Extension.CoordinatePlane → ℝ) (a t : ℝ) :
    HalfSpaceDirichletDifference.difference f a (HalfSpaceW22SeamClosure.boundaryPoint t) =
      difference (fun s ↦ f (HalfSpaceW22SeamClosure.boundaryPoint s)) a t := by
  simp only [HalfSpaceDirichletDifference.difference,
    HalfSpaceTangentialTranslation.tangentShift_boundary, difference]

end SteklovLean.BoundaryLineDifference

/-- info: 'SteklovLean.BoundaryLineDifference.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.difference

/-- info: 'SteklovLean.BoundaryLineDifference.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.memLp

/-- info: 'SteklovLean.BoundaryLineDifference.shift_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.shift_pairing

/-- info: 'SteklovLean.BoundaryLineDifference.integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.integration_by_parts

/-- info: 'SteklovLean.BoundaryLineDifference.product_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.product_rule

/-- info: 'SteklovLean.BoundaryLineDifference.boundary_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifference.boundary_reading
