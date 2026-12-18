module

public import SteklovLean.ConformalVariableOrderPunctureAdmissibility

@[expose] public section

/-!
# Coordinate transport for admissible puncture principal parts

This module isolates the exact finite-dimensional statement needed for
coordinate independence of the conformal paper's admissible growth space.
A coordinate change transports every retained principal part to another
retained principal part up to a bounded remainder.  Once this analytic
transition property is available in both directions, bounded-remainder
admissibility is invariant.
-/

noncomputable section

open Metric Set

namespace SteklovLean.ConformalPunctureCoordinateInvariance

open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open HigherOrderPuncturePrincipalParts

variable {J : Type*} [Fintype J]

/-- Endwise pullback of scalar readings by a family of puncture-coordinate
changes. -/
def pullbackReadings (change : J → ℂ → ℂ) (u : J → ℂ → ℝ) :
    J → ℂ → ℝ :=
  fun l z ↦ u l (change l z)

/-- The precise analytic consequence of a coordinate change used by
admissibility: every principal part of the retained order becomes another
principal part of that order modulo a uniformly bounded remainder. -/
def TransportsPrincipalParts (order : J → ℕ) (R S : J → ℝ)
    (change : J → ℂ → ℂ) : Prop :=
  (∀ l, MapsTo (change l) (ball (0 : ℂ) (R l) \ {0})
      (ball (0 : ℂ) (S l) \ {0})) ∧
    ∀ l (c : Fin (2 * order l + 1) → ℝ),
      ∃ d : Fin (2 * order l + 1) → ℝ, ∃ C : ℝ,
        ∀ z ∈ ball (0 : ℂ) (R l) \ {0},
          |principalPart (order l) c (change l z) -
            principalPart (order l) d z| ≤ C

omit [Fintype J] in
/-- Changing readings on no point of the punctured coordinate disks does not
change the bounded-remainder relation. -/
theorem hasCoefficients_congr_on
    (order : J → ℕ) (R : J → ℝ) {u v : J → ℂ → ℝ}
    (huv : ∀ l, EqOn (u l) (v l) (ball (0 : ℂ) (R l) \ {0})) :
    (∃ c, HasCoefficients order R u c) ↔
      ∃ c, HasCoefficients order R v c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun l ↦ ?_⟩
    obtain ⟨C, hC⟩ := hc l
    exact ⟨C, fun z hz ↦ by rw [← huv l hz]; exact hC z hz⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun l ↦ ?_⟩
    obtain ⟨C, hC⟩ := hc l
    exact ⟨C, fun z hz ↦ by rw [huv l hz]; exact hC z hz⟩

omit [Fintype J] in
/-- A one-way principal-part transition carries every admissible family of
readings to an admissible family. -/
theorem hasCoefficients_pullback
    (order : J → ℕ) (R S : J → ℝ)
    (change : J → ℂ → ℂ)
    (hchange : TransportsPrincipalParts order R S change)
    {u : J → ℂ → ℝ} {c : Coefficients J order}
    (hu : HasCoefficients order S u c) :
    ∃ d : Coefficients J order,
      HasCoefficients order R (pullbackReadings change u) d := by
  classical
  have htransport : ∀ l, ∃ d : Fin (2 * order l + 1) → ℝ, ∃ C : ℝ,
      ∀ z ∈ ball (0 : ℂ) (R l) \ {0},
        |principalPart (order l) (c l) (change l z) -
          principalPart (order l) d z| ≤ C :=
    fun l ↦ hchange.2 l (c l)
  choose d C hprincipal using htransport
  refine ⟨d, fun l ↦ ?_⟩
  obtain ⟨B, hB⟩ := hu l
  refine ⟨B + C l, ?_⟩
  intro z hz
  have hz' := hchange.1 l hz
  calc
    |pullbackReadings change u l z - principalPart (order l) (d l) z| =
        |(u l (change l z) - principalPart (order l) (c l) (change l z)) +
          (principalPart (order l) (c l) (change l z) -
            principalPart (order l) (d l) z)| := by
              congr 1
              simp only [pullbackReadings]
              ring
    _ ≤ |u l (change l z) - principalPart (order l) (c l) (change l z)| +
        |principalPart (order l) (c l) (change l z) -
          principalPart (order l) (d l) z| := abs_add_le _ _
    _ ≤ B + C l := add_le_add (hB _ hz') (hprincipal l z hz)

/-- A pair of inverse coordinate changes, together with the bounded
principal-part transition in both directions. -/
structure AdmissibleCoordinateEquiv (order : J → ℕ) (R S : J → ℝ) where
  toFun : J → ℂ → ℂ
  invFun : J → ℂ → ℂ
  to_transports : TransportsPrincipalParts order R S toFun
  inv_transports : TransportsPrincipalParts order S R invFun
  left_inv : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} →
    invFun l (toFun l z) = z
  right_inv : ∀ l z, z ∈ ball (0 : ℂ) (S l) \ {0} →
    toFun l (invFun l z) = z

/-- Exact coordinate invariance of the admissible bounded-remainder space,
once the holomorphic or antiholomorphic transition has supplied the finite
principal-part transport certificate. -/
theorem admissible_iff_pullback
    (order : J → ℕ) (R S : J → ℝ)
    (e : AdmissibleCoordinateEquiv order R S) (u : J → ℂ → ℝ) :
    (∃ c, HasCoefficients order S u c) ↔
      ∃ d, HasCoefficients order R (pullbackReadings e.toFun u) d := by
  constructor
  · rintro ⟨c, hc⟩
    exact hasCoefficients_pullback order R S e.toFun e.to_transports hc
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ := hasCoefficients_pullback order S R e.invFun
      e.inv_transports hd
    refine (hasCoefficients_congr_on order S (u :=
      pullbackReadings e.invFun (pullbackReadings e.toFun u)) (v := u) ?_).mp ⟨c, hc⟩
    intro l z hz
    simp only [pullbackReadings, e.right_inv l z hz]

end SteklovLean.ConformalPunctureCoordinateInvariance

section AxiomCheck

open SteklovLean.ConformalPunctureCoordinateInvariance

/-- info: 'SteklovLean.ConformalPunctureCoordinateInvariance.admissible_iff_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_iff_pullback

end AxiomCheck
