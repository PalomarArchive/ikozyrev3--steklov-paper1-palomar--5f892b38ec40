module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-!
# Total boundedness from compact restrictions and a small tail

This is the metric gluing step behind the Fourier proof of Rellich compactness.  If every chosen
restriction of a family is totally bounded and one restriction controls the full distance up to an
arbitrarily small uniform error, then the original family is totally bounded.
-/

open Metric Set

namespace SteklovLean.TotallyBoundedByRestrictions

variable {E ι : Type*} [PseudoMetricSpace E]
  (G : ι → Type*) [∀ i, PseudoMetricSpace (G i)]

/-- Compact low-frequency restrictions plus a uniformly small tail imply total boundedness. -/
theorem of_restrictions (s : Set E) (r : ∀ i, E → G i)
    (hcontrol : ∀ ε > 0, ∃ i, ∀ x ∈ s, ∀ y ∈ s,
      dist x y ≤ dist (r i x) (r i y) + ε)
    (hrestricted : ∀ i, TotallyBounded (r i '' s)) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨i, hi⟩ := hcontrol (ε / 2) hε2
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp (hrestricted i) (ε / 4) hε4
  let useful : Set (G i) := {z ∈ t | ∃ x ∈ s, r i x ∈ ball z (ε / 4)}
  have huseful : useful.Finite := ht.subset (by intro z hz; exact hz.1)
  letI : Finite useful := huseful
  have hwitness : ∀ z : useful, ∃ x ∈ s, r i x ∈ ball (z : G i) (ε / 4) :=
    fun z ↦ z.property.2
  let centre : useful → E := fun z ↦ Classical.choose (hwitness z)
  have hcentre_mem (z : useful) : centre z ∈ s := (Classical.choose_spec (hwitness z)).1
  have hcentre_close (z : useful) : r i (centre z) ∈ ball (z : G i) (ε / 4) :=
    (Classical.choose_spec (hwitness z)).2
  let u : Set E := centre '' Set.univ
  refine ⟨u, Set.finite_univ.image centre, ?_⟩
  intro x hx
  have hrx : r i x ∈ r i '' s := ⟨x, hx, rfl⟩
  have hcovx := hcover hrx
  simp only [mem_iUnion] at hcovx
  obtain ⟨z, hz⟩ := hcovx
  obtain ⟨hzt, hzx⟩ := hz
  let zu : useful := ⟨z, hzt, x, hx, hzx⟩
  have hcz : dist z (r i (centre zu)) < ε / 4 := by
    have hc := hcentre_close zu
    change dist (r i (centre zu)) z < ε / 4 at hc
    rwa [dist_comm] at hc
  have hlow : dist (r i x) (r i (centre zu)) < ε / 2 := by
    calc
      dist (r i x) (r i (centre zu)) ≤
          dist (r i x) z + dist z (r i (centre zu)) := dist_triangle _ _ _
      _ < ε / 4 + ε / 4 :=
        add_lt_add hzx hcz
      _ = ε / 2 := by ring
  have hfull : dist x (centre zu) < ε := by
    calc
      dist x (centre zu) ≤ dist (r i x) (r i (centre zu)) + ε / 2 :=
        hi x hx (centre zu) (hcentre_mem zu)
      _ < ε / 2 + ε / 2 := by
        simpa [add_comm] using add_lt_add_right hlow (ε / 2)
      _ = ε := by ring
  refine mem_iUnion.2 ⟨centre zu, ?_⟩
  refine mem_iUnion.2 ⟨⟨zu, trivial, rfl⟩, ?_⟩
  exact hfull

end SteklovLean.TotallyBoundedByRestrictions

section AxiomCheck

/-- info: 'SteklovLean.TotallyBoundedByRestrictions.of_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TotallyBoundedByRestrictions.of_restrictions

end AxiomCheck
