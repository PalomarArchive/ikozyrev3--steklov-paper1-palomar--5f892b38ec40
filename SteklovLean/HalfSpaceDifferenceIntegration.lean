module

public import SteklovLean.HalfSpaceDirichletDifference
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set Function
namespace SteklovLean.HalfSpaceDifferenceIntegration
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference

/-- Tangential shifts cancel on the actual half-plane coordinates. -/
theorem shift_inverse (a : ℝ) (x : CoordinatePlane) :
    tangentShift (-a) (tangentShift a x) = x := by
  ext i
  fin_cases i <;> simp [tangentShift, boundaryPoint]

/-- Pairing transfers a tangential shift to the opposite shift on the second
factor, using the actual restricted half-plane measure. -/
theorem shift_pairing (u w : CoordinatePlane → ℝ) (a : ℝ) :
    (∫ x in upperHalfPlane, u (tangentShift a x) * w x) =
      ∫ x in upperHalfPlane, u x * w (tangentShift (-a) x) := by
  have hh := (tangentShift_upper_measurePreserving a).integral_comp
    (Homeomorph.addRight (boundaryPoint a)).toMeasurableEquiv.measurableEmbedding
    (fun x ↦ u x * w (tangentShift (-a) x))
  simpa only [shift_inverse] using hh

/-- True half-plane discrete integration by parts for L2 factors. All paired
integrals are integrable and the signed step convention is explicit. -/
theorem integration_by_parts {u w : CoordinatePlane → ℝ}
    (hu : MemLp u 2 (volume.restrict upperHalfPlane))
    (hw : MemLp w 2 (volume.restrict upperHalfPlane)) (a : ℝ) :
    Integrable (fun x ↦ difference u a x * w x) (volume.restrict upperHalfPlane) ∧
    Integrable (fun x ↦ u x * difference w (-a) x) (volume.restrict upperHalfPlane) ∧
    (∫ x in upperHalfPlane, difference u a x * w x) =
      -(∫ x in upperHalfPlane, u x * difference w (-a) x) := by
  refine ⟨(memLp hu a).integrable_mul hw, hu.integrable_mul (memLp hw (-a)), ?_⟩
  have h1 := (hu.comp_measurePreserving (tangentShift_upper_measurePreserving a)).integrable_mul hw
  have h0 := hu.integrable_mul hw
  have h2 := hu.integrable_mul (hw.comp_measurePreserving (tangentShift_upper_measurePreserving (-a)))
  change Integrable (fun x ↦ u (tangentShift a x) * w x) (volume.restrict upperHalfPlane) at h1
  change Integrable (fun x ↦ u x * w x) (volume.restrict upperHalfPlane) at h0
  change Integrable (fun x ↦ u x * w (tangentShift (-a) x)) (volume.restrict upperHalfPlane) at h2
  simp only [difference]
  simp_rw [show ∀ b c d : ℝ, (b - c) / a * d = (b * d - c * d) / a by intros; ring,
    show ∀ b c d : ℝ, b * ((c - d) / (-a)) = -((b * c - b * d) / a) by intros; ring]
  rw [integral_div, integral_sub h1 h0, integral_neg, neg_neg, integral_div, integral_sub h2 h0]
  rw [shift_pairing]

/-- The exact product rule separates the principal tangential difference
from the coefficient error in a variable-coefficient boundary equation. -/
theorem product_rule (c u : CoordinatePlane → ℝ) (a : ℝ) (x : CoordinatePlane) :
    difference (fun y ↦ c y * u y) a x =
      c (tangentShift a x) * difference u a x + difference c a x * u x := by
  unfold difference
  ring

end SteklovLean.HalfSpaceDifferenceIntegration

/-- info: 'SteklovLean.HalfSpaceDifferenceIntegration.shift_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceIntegration.shift_inverse

/-- info: 'SteklovLean.HalfSpaceDifferenceIntegration.shift_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceIntegration.shift_pairing

/-- info: 'SteklovLean.HalfSpaceDifferenceIntegration.integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceIntegration.integration_by_parts

/-- info: 'SteklovLean.HalfSpaceDifferenceIntegration.product_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceIntegration.product_rule
