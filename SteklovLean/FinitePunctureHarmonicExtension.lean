module

public import SteklovLean.FinitePunctureValueGluing
public import SteklovLean.HarmonicInteriorGradientEstimate

@[expose] public section

/-!
# Simultaneous removable extension at finitely many punctures

A globally defined function which is harmonic and bounded in every puncture
chart has simultaneous full-disk harmonic extensions.  Their centre values
glue uniquely with the original function on the carrier with one distinct
point adjoined for every end.
-/

noncomputable section

open Metric Set InnerProductSpace

namespace SteklovLean.FinitePunctureHarmonicExtension

open FinitePunctureValueGluing
open HarmonicInteriorGradientEstimate

variable {M J : Type*} [TopologicalSpace M]

/-- Finite-family form of removable singularity for a bounded global
harmonic function.  The result includes the unique glued value function and
full-disk harmonicity in every filled chart. -/
theorem existsUnique_filled_harmonic_extension
    (p : J → OpenPartialHomeomorph M ℂ) (R B : J → ℝ)
    (hR : ∀ l, 0 < R l) (hB : ∀ l, 0 < B l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (u : M → ℝ)
    (hharm : ∀ l, HarmonicOnNhd (u ∘ (p l).symm)
      (ball (0 : ℂ) (R l) \ {0}))
    (hbounded : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} →
      |u ((p l).symm z)| ≤ B l) :
    ∃ v : J → ℂ → ℝ,
      (∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn (v l) (u ∘ (p l).symm)) ∧
      (∀ l, Set.InjOn (filledChartInverse p l) (ball (0 : ℂ) (R l))) ∧
      ∃! w : Filling (M := M) (J := J) → ℝ,
        (∀ q, w (ofOriginal q) = u q) ∧
        ∀ l z, z ∈ ball (0 : ℂ) (R l) →
          w (filledChartInverse p l z) = v l z := by
  have hex : ∀ l, ∃ vl : ℂ → ℝ,
      HarmonicOnNhd vl (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn vl (u ∘ (p l).symm) := by
    intro l
    apply exists_harmonic_extension_full (hR l) (hB l) (hharm l)
    intro z hz
    exact hbounded l z hz
  choose v hvharm hveq using hex
  refine ⟨v, fun l ↦ ⟨hvharm l, hveq l⟩, ?_, ?_⟩
  · intro l
    exact filledChartInverse_injOn p R l (htarget l)
  · apply existsUnique_fillFunction p R hR u v
    intro l z hz hz0
    simpa only [Function.comp_apply] using hveq l ⟨hz, by simpa using hz0⟩

end SteklovLean.FinitePunctureHarmonicExtension

section AxiomCheck

open SteklovLean.FinitePunctureHarmonicExtension

/-- info: 'SteklovLean.FinitePunctureHarmonicExtension.existsUnique_filled_harmonic_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_filled_harmonic_extension

end AxiomCheck
