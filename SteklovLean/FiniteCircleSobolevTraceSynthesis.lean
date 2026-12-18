module

public import SteklovLean.FiniteCircleSobolevSynthesis
public import SteklovLean.ActualBoundarySobolevScale

@[expose] public section

/-!
# The original trace syntheses in the physical Sobolev data carrier

The new finite-localization synthesis reads the same actual circle fields
as the existing B12 and B32 trace operators. No abstract replacement of the
physical Fourier realization is involved.
-/

noncomputable section

open MeasureTheory Filter

namespace SteklovLean.FiniteCircleSobolevSynthesis

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2

/-- The half-order local synthesis is exactly the original i12 field. -/
theorem circleSynthesis_half (f : B12 Unit) :
    circleSynthesis (by norm_num : (0 : ℝ) ≤ 1 / 2) f = i12 f () := rfl

/-- The three-half-order local synthesis is exactly the original value field. -/
theorem circleSynthesis_threehalf (f : B32 Unit) :
    circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) f = i12 (j32 f) () := by
  have he : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (j32 f) =
      conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    rw [conjugateSymmetricFiniteHsInclusion_apply_coeff,
      conjugateSymmetricFiniteHsInclusion_apply_coeff, j32_apply_coeff]
  change ((boundaryFourierRealEquiv (κ := Unit)).symm
    (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) f)) () = _
  rw [← he]
  rfl

end SteklovLean.FiniteCircleSobolevSynthesis

section AxiomCheck

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_half

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_threehalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_threehalf

end AxiomCheck
