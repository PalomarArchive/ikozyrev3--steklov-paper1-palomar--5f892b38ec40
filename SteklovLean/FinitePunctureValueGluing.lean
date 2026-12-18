module

public import SteklovLean.PhysicalPunctureChart

@[expose] public section

/-!
# Carrier-level gluing at finitely many punctures

For a finite family of ends, the filled carrier has one new point for every
end, rather than the single point of `OnePoint M`.  This module constructs the
carrier `M ⊕ J`, the inverse puncture-chart readings, and the unique global
function obtained from a function on `M` and compatible full-disk extensions.

This is the value-gluing part of conformal compactification.  The topology,
smooth atlas, compactness and filled metric are separate subsequent steps.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Metric Set

namespace SteklovLean.FinitePunctureValueGluing

variable {M J A : Type*} [TopologicalSpace M]

/-- The carrier obtained by adjoining one labelled point for every end. -/
abbrev Filling := M ⊕ J

def ofOriginal (q : M) : Filling (M := M) (J := J) := Sum.inl q

def puncture (l : J) : Filling (M := M) (J := J) := Sum.inr l

theorem ofOriginal_injective :
    Function.Injective (ofOriginal : M → Filling (M := M) (J := J)) :=
  Sum.inl_injective

theorem puncture_injective :
    Function.Injective (puncture : J → Filling (M := M) (J := J)) :=
  Sum.inr_injective

theorem ofOriginal_ne_puncture (q : M) (l : J) : ofOriginal q ≠ puncture l :=
  Sum.inl_ne_inr

/-- The set-theoretic inverse of the filled chart: zero is sent to the new
labelled puncture and every nonzero point is read through the old end chart. -/
def filledChartInverse (p : J → OpenPartialHomeomorph M ℂ) (l : J) (z : ℂ) :
    Filling (M := M) (J := J) :=
  if z = 0 then puncture l else ofOriginal ((p l).symm z)

@[simp] theorem filledChartInverse_zero
    (p : J → OpenPartialHomeomorph M ℂ) (l : J) :
    filledChartInverse p l 0 = puncture l := by
  simp [filledChartInverse]

theorem filledChartInverse_of_ne
    (p : J → OpenPartialHomeomorph M ℂ) (l : J) {z : ℂ} (hz : z ≠ 0) :
    filledChartInverse p l z = ofOriginal ((p l).symm z) := by
  simp [filledChartInverse, hz]

/-- If the old chart has the claimed punctured-disk target, adjoining its
centre makes the inverse chart injective on the whole disk. -/
theorem filledChartInverse_injOn
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J)
    (htarget : (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    Set.InjOn (filledChartInverse p l) (ball (0 : ℂ) (R l)) := by
  intro z hz w hw hzw
  by_cases hz0 : z = 0
  · subst z
    by_cases hw0 : w = 0
    · exact hw0.symm
    · simp [filledChartInverse, puncture, ofOriginal, hw0] at hzw
  · by_cases hw0 : w = 0
    · subst w
      simp [filledChartInverse, puncture, ofOriginal, hz0] at hzw
    · have hzmem : z ∈ (p l).target := by
        rw [htarget]
        exact ⟨hz, by simpa using hz0⟩
      have hwmem : w ∈ (p l).target := by
        rw [htarget]
        exact ⟨hw, by simpa using hw0⟩
      apply (p l).symm.injOn hzmem hwmem
      have hinl : (Sum.inl ((p l).symm z) : M ⊕ J) =
          Sum.inl ((p l).symm w) := by
        simpa [filledChartInverse, ofOriginal, hz0, hw0] using hzw
      exact Sum.inl.inj hinl

/-- Extend a function by assigning to puncture `l` the centre value of its
full-disk local extension `v l`. -/
def fillFunction (u : M → A) (v : J → ℂ → A) : Filling (M := M) (J := J) → A :=
  Sum.elim u (fun l ↦ v l 0)

@[simp] theorem fillFunction_ofOriginal (u : M → A) (v : J → ℂ → A) (q : M) :
    fillFunction u v (ofOriginal q) = u q := rfl

@[simp] theorem fillFunction_puncture (u : M → A) (v : J → ℂ → A) (l : J) :
    fillFunction u v (puncture l) = v l 0 := rfl

/-- Compatible full-disk extensions are literal chart readings of the glued
function, including at the newly added centre. -/
theorem fillFunction_filledChartInverse
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (u : M → A) (v : J → ℂ → A)
    (hcompat : ∀ l z, z ∈ ball (0 : ℂ) (R l) → z ≠ 0 →
      v l z = u ((p l).symm z))
    (l : J) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (R l)) :
    fillFunction u v (filledChartInverse p l z) = v l z := by
  by_cases hz0 : z = 0
  · subst z
    simp [filledChartInverse, puncture, fillFunction]
  · rw [filledChartInverse_of_ne p l hz0, fillFunction_ofOriginal]
    exact (hcompat l z hz hz0).symm

/-- There is exactly one function on the filled carrier which restricts to
`u` on the original surface and reads as every compatible extension `v l` in
the corresponding filled disk. -/
theorem existsUnique_fillFunction
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) (u : M → A) (v : J → ℂ → A)
    (hcompat : ∀ l z, z ∈ ball (0 : ℂ) (R l) → z ≠ 0 →
      v l z = u ((p l).symm z)) :
    ∃! w : Filling (M := M) (J := J) → A,
      (∀ q, w (ofOriginal q) = u q) ∧
      ∀ l z, z ∈ ball (0 : ℂ) (R l) →
        w (filledChartInverse p l z) = v l z := by
  refine ⟨fillFunction u v, ?_, ?_⟩
  · exact ⟨fun q ↦ rfl,
      fun l z hz ↦ fillFunction_filledChartInverse p R u v hcompat l hz⟩
  · intro w hw
    funext x
    cases x with
    | inl q => exact hw.1 q
    | inr l =>
        have hzero : (0 : ℂ) ∈ ball 0 (R l) := by
          simpa [mem_ball] using hR l
        have h := hw.2 l 0 hzero
        change w (puncture l) = fillFunction u v (puncture l)
        rw [filledChartInverse_zero] at h
        rw [h, fillFunction_puncture]

end SteklovLean.FinitePunctureValueGluing

section AxiomCheck

open SteklovLean.FinitePunctureValueGluing

/-- info: 'SteklovLean.FinitePunctureValueGluing.existsUnique_fillFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_fillFunction

end AxiomCheck
