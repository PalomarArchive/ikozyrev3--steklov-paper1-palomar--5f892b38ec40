module

public import SteklovLean.ConformalVariableOrderAsymptoticData
public import SteklovLean.HigherOrderPunctureCoefficientUniqueness

@[expose] public section

/-!
# Endwise admissibility and its canonical coefficient map

This module lifts the single-puncture uniqueness theorem to an arbitrary
finite family of punctures with varying retained orders.  On the family of
local puncture-coordinate readings, functions admitting bounded remainders
form a real vector space, and their principal coefficients define a genuine
linear map.  Thus the uniqueness and linearity assertions in part (a) of the
paper's structure lemma no longer have to be fields of a later global
geometric package.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Metric Set

namespace SteklovLean.ConformalVariableOrderPunctureAdmissibility

open ConformalVariableOrderAsymptoticData
open HigherOrderPuncturePrincipalParts
open HigherOrderPunctureCoefficientUniqueness

variable {J : Type*} [Fintype J] (order : J → ℕ) (R : J → ℝ)

/-- Endwise bounded-remainder relation in the actual puncture coordinates.
The family `u l` is the reading of one global function in end chart `l`. -/
def HasCoefficients (u : J → ℂ → ℝ) (c : Coefficients J order) : Prop :=
  ∀ l, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) (R l) \ {0},
    |u l z - principalPart (order l) (c l) z| ≤ M

theorem hasCoefficients_zero : HasCoefficients order R 0 0 := by
  intro l
  refine ⟨0, ?_⟩
  intro z hz
  simp [principalPart]

theorem HasCoefficients.add {u v : J → ℂ → ℝ}
    {c d : Coefficients J order}
    (hu : HasCoefficients order R u c) (hv : HasCoefficients order R v d) :
    HasCoefficients order R (u + v) (c + d) := by
  intro l
  obtain ⟨Mu, hMu⟩ := hu l
  obtain ⟨Mv, hMv⟩ := hv l
  refine ⟨Mu + Mv, ?_⟩
  intro z hz
  simp only [Pi.add_apply]
  rw [show principalPart (order l) (c l + d l) =
      principalPart (order l) (c l) + principalPart (order l) (d l) by
        exact principalPart_add (order l) (c l) (d l)]
  calc
    |u l z + v l z -
        (principalPart (order l) (c l) + principalPart (order l) (d l)) z| =
        |(u l z - principalPart (order l) (c l) z) +
          (v l z - principalPart (order l) (d l) z)| := by
            congr 1
            simp only [Pi.add_apply]
            ring
    _ ≤ |u l z - principalPart (order l) (c l) z| +
        |v l z - principalPart (order l) (d l) z| := abs_add_le _ _
    _ ≤ Mu + Mv := add_le_add (hMu z hz) (hMv z hz)

theorem HasCoefficients.smul (a : ℝ) {u : J → ℂ → ℝ}
    {c : Coefficients J order} (hu : HasCoefficients order R u c) :
    HasCoefficients order R (a • u) (a • c) := by
  intro l
  obtain ⟨M, hM⟩ := hu l
  refine ⟨|a| * M, ?_⟩
  intro z hz
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show principalPart (order l) (a • c l) =
      a • principalPart (order l) (c l) by
        exact principalPart_smul (order l) a (c l)]
  change |a * u l z - a * principalPart (order l) (c l) z| ≤ |a| * M
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg a)

/-- Varying-order coefficient vectors are unique simultaneously at every
end.  This is the finite-family form used by the global admissible space. -/
theorem coefficients_unique (hR : ∀ l, 0 < R l) {u : J → ℂ → ℝ}
    {c d : Coefficients J order}
    (hc : HasCoefficients order R u c) (hd : HasCoefficients order R u d) :
    c = d := by
  funext l
  obtain ⟨Mc, hMc⟩ := hc l
  obtain ⟨Md, hMd⟩ := hd l
  exact coefficients_unique_of_bounded_remainders
    (order l) (c l) (d l) (hR l) hMc hMd

/-- Local end readings which admit a principal coefficient vector. -/
def admissibleSubmodule : Submodule ℝ (J → ℂ → ℝ) where
  carrier := {u | ∃ c, HasCoefficients order R u c}
  zero_mem' := ⟨0, hasCoefficients_zero order R⟩
  add_mem' := by
    rintro u v ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, HasCoefficients.add (order := order) (R := R) hc hd⟩
  smul_mem' := by
    rintro a u ⟨c, hc⟩
    exact ⟨a • c, HasCoefficients.smul (order := order) (R := R) a hc⟩

public def chosenCoefficients (u : admissibleSubmodule order R) :
    Coefficients J order :=
  Classical.choose u.property

private theorem chosenCoefficients_spec (u : admissibleSubmodule order R) :
    HasCoefficients order R u (chosenCoefficients order R u) :=
  Classical.choose_spec u.property

/-- Canonical simultaneous coefficient extraction.  Its linearity is a
theorem derived from bounded-remainder uniqueness, rather than an input. -/
def coefficientMap (hR : ∀ l, 0 < R l) :
    admissibleSubmodule order R →ₗ[ℝ] Coefficients J order where
  toFun := chosenCoefficients order R
  map_add' := by
    intro u v
    apply coefficients_unique order R hR
    · exact chosenCoefficients_spec order R (u + v)
    · exact HasCoefficients.add (order := order) (R := R)
        (chosenCoefficients_spec order R u) (chosenCoefficients_spec order R v)
  map_smul' := by
    intro a u
    apply coefficients_unique order R hR
    · exact chosenCoefficients_spec order R (a • u)
    · exact HasCoefficients.smul (order := order) (R := R) a
        (chosenCoefficients_spec order R u)

theorem coefficientMap_hasCoefficients (hR : ∀ l, 0 < R l)
    (u : admissibleSubmodule order R) :
    HasCoefficients order R u (coefficientMap order R hR u) :=
  chosenCoefficients_spec order R u

/-- Any supplied coefficient vector satisfying the endwise bounds equals the
canonical linear coefficient extraction. -/
theorem coefficientMap_eq_of_hasCoefficients (hR : ∀ l, 0 < R l)
    (u : admissibleSubmodule order R) (c : Coefficients J order)
    (hc : HasCoefficients order R u c) :
    coefficientMap order R hR u = c :=
  coefficients_unique order R hR (coefficientMap_hasCoefficients order R hR u) hc

end SteklovLean.ConformalVariableOrderPunctureAdmissibility

section AxiomCheck

open SteklovLean.ConformalVariableOrderPunctureAdmissibility

/-- info: 'SteklovLean.ConformalVariableOrderPunctureAdmissibility.coefficients_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficients_unique

/-- info: 'SteklovLean.ConformalVariableOrderPunctureAdmissibility.coefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientMap

end AxiomCheck
