module

public import SteklovLean.HigherOrderPunctureCoefficientUniqueness
public import SteklovLean.HarmonicInteriorGradientEstimate

@[expose] public section

/-!
# Harmonic extension of an arbitrary-order regular part

This is the local removable-singularity step in part (a) of the conformal
paper's structure lemma.  Once an admissible harmonic function is written as
an arbitrary-order principal part plus a bounded remainder, the remainder is
harmonic on the punctured disk and extends harmonically across the puncture.
-/

noncomputable section

open InnerProductSpace Metric Set

namespace SteklovLean.HigherOrderPunctureRegularPart

open HigherOrderPuncturePrincipalParts
open HigherOrderPunctureCoefficientUniqueness
open HarmonicInteriorGradientEstimate

/-- Subtracting the prescribed principal part leaves a harmonic function on
the punctured disk. -/
theorem harmonicOnNhd_sub_principalPart
    {u : ℂ → ℝ} {R : ℝ} (N : ℕ) (c : Fin (2 * N + 1) → ℝ)
    (hu : HarmonicOnNhd u (ball 0 R \ {0})) :
    HarmonicOnNhd (u - principalPart N c) (ball 0 R \ {0}) := by
  intro z hz
  exact (hu z hz).sub (harmonicAt_principalPart N c hz.2)

/-- A bounded regular remainder extends harmonically over the full disk.
The extension agrees with the literal difference `u - principalPart N c`
at every nonzero point of the disk. -/
theorem exists_regularPart_extension
    {u : ℂ → ℝ} {R M : ℝ} (N : ℕ) (c : Fin (2 * N + 1) → ℝ)
    (hR : 0 < R) (hM : 0 < M)
    (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hbounded : ∀ z ∈ ball 0 R \ {0},
      |u z - principalPart N c z| ≤ M) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball 0 R) ∧
      (ball 0 R \ {0}).EqOn v (u - principalPart N c) := by
  exact exists_harmonic_extension_full hR hM
    (harmonicOnNhd_sub_principalPart N c hu) hbounded

/-- Local form of part (a) of the paper's structure lemma: the supplied
principal coefficients are the unique coefficients leaving a bounded
remainder, and that remainder extends harmonically across the puncture. -/
theorem coefficients_unique_and_exists_regularPart_extension
    {u : ℂ → ℝ} {R M : ℝ} (N : ℕ) (c : Fin (2 * N + 1) → ℝ)
    (hR : 0 < R) (hM : 0 < M)
    (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hbounded : ∀ z ∈ ball 0 R \ {0},
      |u z - principalPart N c z| ≤ M) :
    (∀ (d : Fin (2 * N + 1) → ℝ) {Md : ℝ},
      (∀ z ∈ ball 0 R \ {0}, |u z - principalPart N d z| ≤ Md) → d = c) ∧
      ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball 0 R) ∧
        (ball 0 R \ {0}).EqOn v (u - principalPart N c) := by
  constructor
  · intro d Md hd
    exact coefficients_unique_of_bounded_remainders N d c hR hd hbounded
  · exact exists_regularPart_extension N c hR hM hu hbounded

end SteklovLean.HigherOrderPunctureRegularPart

section AxiomCheck

/-- info: 'SteklovLean.HigherOrderPunctureRegularPart.harmonicOnNhd_sub_principalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherOrderPunctureRegularPart.harmonicOnNhd_sub_principalPart

/-- info: 'SteklovLean.HigherOrderPunctureRegularPart.exists_regularPart_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherOrderPunctureRegularPart.exists_regularPart_extension

/-- info: 'SteklovLean.HigherOrderPunctureRegularPart.coefficients_unique_and_exists_regularPart_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherOrderPunctureRegularPart.coefficients_unique_and_exists_regularPart_extension

end AxiomCheck
