module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FlatPlaneStrongMaximumPrinciple

@[expose] public section

/-!
# Strong maximum principle through a local harmonic reading

This file packages the analytic passage from a harmonic coordinate reading back to the physical
function.  The hypotheses record exactly the remaining chart facts: the physical neighborhood is
open, its coordinate map is continuous at the point, the reading agrees pointwise there, and every
point of the planar reading domain has a physical preimage.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace SteklovLean.LocalHarmonicReadingStrongMaximum

variable {M E : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A physical maximum on the chart domain becomes local constancy when viewed through a genuine local
harmonic coordinate reading. -/
theorem eventuallyEq_const_of_isMaxOn_reading
    (plane : ℂ ≃ₗᵢ[ℝ] E)
    {f : M → ℝ} {r : E → ℝ} {S : Set M} {V : Set E} {k : M → E} {q : M}
    (hS : IsOpen S) (hq : q ∈ S) (hk : ContinuousAt k q)
    (heq : EqOn f (r ∘ k) S)
    (hV : IsOpen V) (hkq : k q ∈ V)
    (hr : InnerProductSpace.HarmonicOnNhd r V)
    (hsurj : ∀ z ∈ V, ∃ p ∈ S, k p = z)
    (hmax : IsMaxOn f S q) :
    f =ᶠ[𝓝 q] Function.const M (f q) := by
  have hrmax : IsMaxOn r V (k q) := by
    rw [isMaxOn_iff]
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hsurj z hz
    calc
      r (k p) = f p := (heq hp).symm
      _ ≤ f q := isMaxOn_iff.mp hmax p hp
      _ = r (k q) := heq hq
  have hrconst := FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMaxOn
    plane hV hkq hr hrmax
  have hback := hk.eventually hrconst
  filter_upwards [hS.mem_nhds hq, hback] with p hpS hp
  calc
    f p = r (k p) := heq hpS
    _ = r (k q) := hp
    _ = f q := (heq hq).symm

/-- The corresponding physical local-constancy conclusion at a global minimum. -/
theorem eventuallyEq_const_of_isMinOn_reading
    (plane : ℂ ≃ₗᵢ[ℝ] E)
    {f : M → ℝ} {r : E → ℝ} {S : Set M} {V : Set E} {k : M → E} {q : M}
    (hS : IsOpen S) (hq : q ∈ S) (hk : ContinuousAt k q)
    (heq : EqOn f (r ∘ k) S)
    (hV : IsOpen V) (hkq : k q ∈ V)
    (hr : InnerProductSpace.HarmonicOnNhd r V)
    (hsurj : ∀ z ∈ V, ∃ p ∈ S, k p = z)
    (hmin : IsMinOn f S q) :
    f =ᶠ[𝓝 q] Function.const M (f q) := by
  have hrmin : IsMinOn r V (k q) := by
    rw [isMinOn_iff]
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hsurj z hz
    calc
      r (k q) = f q := (heq hq).symm
      _ ≤ f p := isMinOn_iff.mp hmin p hp
      _ = r (k p) := heq hp
  have hrconst := FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMinOn
    plane hV hkq hr hrmin
  have hback := hk.eventually hrconst
  filter_upwards [hS.mem_nhds hq, hback] with p hpS hp
  calc
    f p = r (k p) := heq hpS
    _ = r (k q) := hp
    _ = f q := (heq hq).symm

end SteklovLean.LocalHarmonicReadingStrongMaximum

section AxiomCheck

/-- info: 'SteklovLean.LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMaxOn_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMaxOn_reading

/-- info: 'SteklovLean.LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMinOn_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMinOn_reading

end AxiomCheck
