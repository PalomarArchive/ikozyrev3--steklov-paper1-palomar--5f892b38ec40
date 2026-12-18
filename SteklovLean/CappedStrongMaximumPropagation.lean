module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CappedEndMaximumPrinciple
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Propagating a capped extremum to the physical boundary

This file isolates the topological part of the strong maximum-principle argument used after
filling a regular end puncture.  If a global extremum at every ordinary off-boundary point makes
the function locally constant there, the corresponding level set is clopen unless it already
meets the boundary.  Since every connected component meets the physical boundary, the extremal
value must therefore occur on that boundary.

No Laplacian or comparison function occurs here.  The remaining analytic input is local: prove
local constancy at an ordinary interior extremum in a conformal harmonic chart.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace SteklovLean.CappedStrongMaximumPropagation

variable {M : Type*} [TopologicalSpace M]

/-- A global maximum propagates to the declared boundary once ordinary off-boundary maximizers
are locally constant and every connected component meets the boundary. -/
theorem exists_boundary_value_eq_of_isMaxOn
    {u : OnePoint M → ℝ} {bdry : Set M} (hu : Continuous u)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hlocal : ∀ q : M, q ∉ bdry → IsMaxOn u Set.univ (q : OnePoint M) →
      (fun x : M ↦ u (x : OnePoint M)) =ᶠ[nhds q] Function.const M (u (q : OnePoint M)))
    (q : M) (hqmax : IsMaxOn u Set.univ (q : OnePoint M)) :
    ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M) := by
  by_contra hnone
  push_neg at hnone
  let S : Set M := {x | u (x : OnePoint M) = u (q : OnePoint M)}
  have hSclosed : IsClosed S := by
    exact isClosed_eq (hu.comp OnePoint.continuous_coe) continuous_const
  have hSopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro x hxS
    have hxnb : x ∉ bdry := by
      intro hxb
      exact hnone x hxb hxS
    have hxmax : IsMaxOn u Set.univ (x : OnePoint M) := by
      rw [isMaxOn_iff]
      intro y _
      rw [hxS]
      exact isMaxOn_iff.mp hqmax y (Set.mem_univ y)
    filter_upwards [hlocal x hxnb hxmax] with y hy
    change u (y : OnePoint M) = u (q : OnePoint M)
    exact hy.trans hxS
  have hqS : q ∈ S := rfl
  obtain ⟨b, hbcomp, hbbdry⟩ := hcomponents q
  have hbS : b ∈ S := IsClopen.connectedComponent_subset
    (show IsClopen S from ⟨hSclosed, hSopen⟩) hqS hbcomp
  exact hnone b hbbdry hbS

/-- The minimum analogue, obtained from the same clopen-level-set argument. -/
theorem exists_boundary_value_eq_of_isMinOn
    {u : OnePoint M → ℝ} {bdry : Set M} (hu : Continuous u)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hlocal : ∀ q : M, q ∉ bdry → IsMinOn u Set.univ (q : OnePoint M) →
      (fun x : M ↦ u (x : OnePoint M)) =ᶠ[nhds q] Function.const M (u (q : OnePoint M)))
    (q : M) (hqmin : IsMinOn u Set.univ (q : OnePoint M)) :
    ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M) := by
  by_contra hnone
  push_neg at hnone
  let S : Set M := {x | u (x : OnePoint M) = u (q : OnePoint M)}
  have hSclosed : IsClosed S := by
    exact isClosed_eq (hu.comp OnePoint.continuous_coe) continuous_const
  have hSopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro x hxS
    have hxnb : x ∉ bdry := by
      intro hxb
      exact hnone x hxb hxS
    have hxmin : IsMinOn u Set.univ (x : OnePoint M) := by
      rw [isMinOn_iff]
      intro y _
      rw [hxS]
      exact isMinOn_iff.mp hqmin y (Set.mem_univ y)
    filter_upwards [hlocal x hxnb hxmin] with y hy
    change u (y : OnePoint M) = u (q : OnePoint M)
    exact hy.trans hxS
  have hqS : q ∈ S := rfl
  obtain ⟨b, hbcomp, hbbdry⟩ := hcomponents q
  have hbS : b ∈ S := IsClopen.connectedComponent_subset
    (show IsClopen S from ⟨hSclosed, hSopen⟩) hqS hbcomp
  exact hnone b hbbdry hbS

end SteklovLean.CappedStrongMaximumPropagation

section AxiomCheck

/-- info: 'SteklovLean.CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMaxOn

/-- info: 'SteklovLean.CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMinOn

end AxiomCheck
