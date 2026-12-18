module

public import SteklovLean.ConformalGlobalAdmissibleSpace
public import SteklovLean.FinitePunctureHarmonicExtension

@[expose] public section

/-!
# Filled representatives of zero-principal elements of the literal kernel

The canonical coefficient map on the literal global kernel records the
coefficient vector appearing in its actual puncture-chart readings.  If that
vector is zero, the defining bounded-remainder estimate is a bound for the
reading itself.  Together with flat harmonicity in the puncture coordinates,
the simultaneous removable-singularity theorem therefore constructs one
function on the finite filling and full-disk harmonic readings at every new
point.
-/

noncomputable section

open Metric Set InnerProductSpace

namespace SteklovLean.ConformalLiteralKernelFilledExtension

open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open HigherOrderPuncturePrincipalParts
open FinitePunctureValueGluing
open FinitePunctureHarmonicExtension

set_option autoImplicit false

variable {M J B : Type*} [TopologicalSpace M] [Fintype J]
  [AddCommGroup B] [Module ℝ B]

/-- A zero canonical principal vector gives a simultaneous filled harmonic
representative.  The only analytic input still exposed here is flat
harmonicity of the genuine puncture-chart readings; their boundedness is
derived from membership in the literal global kernel. -/
theorem existsUnique_filled_extension_of_kernelCoefficient_eq_zero
    (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
    (p : J → OpenPartialHomeomorph M ℂ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B)
    (u : zeroBoundaryKernel order R p smoothHarmonic trace)
    (hcoeff : kernelCoefficientMap order R hR p smoothHarmonic trace u = 0)
    (hharm : ∀ l, HarmonicOnNhd (chartReadings p u.1 l)
      (ball (0 : ℂ) (R l) \ {0})) :
    ∃ (bound : J → ℝ) (v : J → ℂ → ℝ),
      (∀ l, 0 < bound l) ∧
      (∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn
          (v l) (chartReadings p u.1 l)) ∧
      (∀ l, Set.InjOn (filledChartInverse p l) (ball (0 : ℂ) (R l))) ∧
      ∃! w : Filling (M := M) (J := J) → ℝ,
        (∀ q, w (ofOriginal q) = u.1 q) ∧
        ∀ l z, z ∈ ball (0 : ℂ) (R l) →
          w (filledChartInverse p l z) = v l z := by
  have hc : HasCoefficients order R (chartReadings p u.1)
      (kernelCoefficientMap order R hR p smoothHarmonic trace u) := by
    exact globalCoefficientMap_hasCoefficients order R hR p
      (admissibleHarmonicToAdmissible order R p smoothHarmonic
        (zeroBoundaryToHarmonic order R p smoothHarmonic trace u))
  rw [hcoeff] at hc
  choose M hM using hc
  let bound : J → ℝ := fun l ↦ |M l| + 1
  have hbound_pos (l : J) : 0 < bound l := by
    dsimp only [bound]
    positivity
  have hbounded (l : J) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) (R l) \ {0}) :
      |u.1 ((p l).symm z)| ≤ bound l := by
    have h := hM l z hz
    simp only [chartReadings_apply, Pi.zero_apply, principalPart, zero_mul,
      Finset.sum_const_zero, add_zero, sub_zero] at h
    exact h.trans ((le_abs_self (M l)).trans (by
      dsimp only [bound]
      linarith))
  obtain ⟨v, hv, hinj, hw⟩ :=
    existsUnique_filled_harmonic_extension p R bound hR hbound_pos htarget
      u.1 hharm hbounded
  exact ⟨bound, v, hbound_pos, hv, hinj, hw⟩

end SteklovLean.ConformalLiteralKernelFilledExtension

section AxiomCheck

/-- info: 'SteklovLean.ConformalLiteralKernelFilledExtension.existsUnique_filled_extension_of_kernelCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLiteralKernelFilledExtension.existsUnique_filled_extension_of_kernelCoefficient_eq_zero

end AxiomCheck
