module

public import SteklovLean.ConformalCutoffPrincipalFamily
public import SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-!
# Continuous filled corrections preserve puncture coefficients

A continuous scalar function on the compact filled surface is globally
bounded.  Its restriction to the original punctured surface therefore has
zero principal coefficients at every end.  Adding such a restriction to the
literal cutoff principal family preserves the prescribed coefficient vector
on the full puncture radii.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Metric Set

namespace SteklovLean.ConformalFilledContinuousPunctureBound

open ConformalCutoffPrincipalFamily
open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureCutoffFamily
open FinitePunctureValueGluing
open HigherOrderPuncturePrincipalParts

variable {M J : Type*} [TopologicalSpace M] [Fintype J]
  [TopologicalSpace (Filling (M := M) (J := J))]
  [CompactSpace (Filling (M := M) (J := J))]

/-- The restriction of a continuous function on the compact filling has zero
principal coefficients on every full puncture chart. -/
theorem hasCoefficients_zero_of_continuous_filled
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (U : Filling (M := M) (J := J) → ℝ) (hU : Continuous U) :
    HasCoefficients order R
      (chartReadings p (fun q ↦ U (ofOriginal q))) 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  intro l
  refine ⟨C, ?_⟩
  intro z hz
  have hbound := hC (ofOriginal ((p l).symm z)) (mem_univ _)
  simpa [chartReadings_apply, principalPart, Real.norm_eq_abs] using hbound

/-- Adding a continuous filled correction to the literal cutoff principal
family leaves its prescribed full-radius coefficient vector unchanged. -/
theorem hasCoefficients_continuous_filled_add_cutoffPrincipal
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {mu : J → ℂ → ℝ} {r rho : J → ℝ}
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (hr : ∀ l, 0 < r l)
    (U : Filling (M := M) (J := J) → ℝ) (hU : Continuous U)
    (c : Coefficients J order) :
    HasCoefficients order R
      (chartReadings p (fun q ↦
        U (ofOriginal q) + cutoffPrincipal order p data c q)) c := by
  have hzero := hasCoefficients_zero_of_continuous_filled order R p U hU
  have hprincipal := hasCoefficients_cutoffPrincipal_full_radius
    order p htarget hdisj data hr c
  have hreadings :
      chartReadings p (fun q ↦
          U (ofOriginal q) + cutoffPrincipal order p data c q) =
        chartReadings p (fun q ↦ U (ofOriginal q)) +
          chartReadings p (cutoffPrincipal order p data c) := by
    funext l z
    rfl
  rw [hreadings]
  simpa only [zero_add] using
    hzero.add (order := order) (R := R) hprincipal

/-- A literal linear family of continuous filled corrections produces a
literal linear family of corrected functions with exactly the requested
coefficient vector at every end.  This is the coefficient-level interface
used by the compact energy correction family. -/
theorem linear_family_hasCoefficients_add_cutoffPrincipal
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {mu : J → ℂ → ℝ} {r rho : J → ℝ}
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (hr : ∀ l, 0 < r l)
    (F : Coefficients J order →ₗ[ℝ]
      (Filling (M := M) (J := J) → ℝ))
    (hF : ∀ c, Continuous (F c)) :
    ∀ c : Coefficients J order,
      HasCoefficients order R
        (chartReadings p (fun q ↦
          F c (ofOriginal q) + cutoffPrincipal order p data c q)) c := by
  intro c
  exact hasCoefficients_continuous_filled_add_cutoffPrincipal
    order p htarget hdisj data hr (F c) (hF c) c

end SteklovLean.ConformalFilledContinuousPunctureBound

section AxiomCheck

open SteklovLean.ConformalFilledContinuousPunctureBound

/-- info: 'SteklovLean.ConformalFilledContinuousPunctureBound.hasCoefficients_zero_of_continuous_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCoefficients_zero_of_continuous_filled

/-- info: 'SteklovLean.ConformalFilledContinuousPunctureBound.hasCoefficients_continuous_filled_add_cutoffPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCoefficients_continuous_filled_add_cutoffPrincipal

/-- info: 'SteklovLean.ConformalFilledContinuousPunctureBound.linear_family_hasCoefficients_add_cutoffPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linear_family_hasCoefficients_add_cutoffPrincipal

end AxiomCheck
