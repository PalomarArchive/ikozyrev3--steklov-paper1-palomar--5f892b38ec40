module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CappedStrongMaximumPropagation

@[expose] public section

/-!
# Capped strong maximum propagation from a physical representative

This file transfers local constancy of a physical representative `f : M → ℝ` to the restriction
of a continuous capped function `u : OnePoint M → ℝ`, provided their values agree on `M`.  It then
feeds that fact into the componentwise boundary-propagation theorem.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace SteklovLean.CappedStrongMaximumFromPhysical

variable {M : Type*} [TopologicalSpace M]

/-- A capped maximum propagates to the physical boundary when the matching physical
representative has the local strong maximum property at every off-boundary point. -/
theorem exists_boundary_value_eq_of_isMaxOn_physical
    {u : OnePoint M → ℝ} {f : M → ℝ} {bdry interiorPts : Set M}
    (hu : Continuous u) (hopen : IsOpen interiorPts)
    (heq : EqOn (fun p : M ↦ u (p : OnePoint M)) f interiorPts)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hinterior : ∀ q : M, q ∉ bdry → q ∈ interiorPts)
    (hstrong : ∀ q ∈ interiorPts, IsMaxOn f interiorPts q →
      f =ᶠ[𝓝 q] Function.const M (f q))
    (q : M) (hqmax : IsMaxOn u Set.univ (q : OnePoint M)) :
    ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M) := by
  apply CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMaxOn
    hu hcomponents ?_ q hqmax
  intro p hpbdry hpmax
  have hpI := hinterior p hpbdry
  have hfmax : IsMaxOn f interiorPts p := by
    rw [isMaxOn_iff]
    intro y hy
    rw [← heq hy, ← heq hpI]
    exact isMaxOn_iff.mp hpmax (y : OnePoint M) (Set.mem_univ _)
  have hlocal := hstrong p hpI hfmax
  filter_upwards [hopen.mem_nhds hpI, hlocal] with y hyI hy
  change u (y : OnePoint M) = u (p : OnePoint M)
  calc
    u (y : OnePoint M) = f y := heq hyI
    _ = f p := by simpa only [Function.const_apply] using hy
    _ = u (p : OnePoint M) := (heq hpI).symm

/-- The corresponding capped minimum propagation theorem. -/
theorem exists_boundary_value_eq_of_isMinOn_physical
    {u : OnePoint M → ℝ} {f : M → ℝ} {bdry interiorPts : Set M}
    (hu : Continuous u) (hopen : IsOpen interiorPts)
    (heq : EqOn (fun p : M ↦ u (p : OnePoint M)) f interiorPts)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hinterior : ∀ q : M, q ∉ bdry → q ∈ interiorPts)
    (hstrong : ∀ q ∈ interiorPts, IsMinOn f interiorPts q →
      f =ᶠ[𝓝 q] Function.const M (f q))
    (q : M) (hqmin : IsMinOn u Set.univ (q : OnePoint M)) :
    ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M) := by
  apply CappedStrongMaximumPropagation.exists_boundary_value_eq_of_isMinOn
    hu hcomponents ?_ q hqmin
  intro p hpbdry hpmin
  have hpI := hinterior p hpbdry
  have hfmin : IsMinOn f interiorPts p := by
    rw [isMinOn_iff]
    intro y hy
    rw [← heq hy, ← heq hpI]
    exact isMinOn_iff.mp hpmin (y : OnePoint M) (Set.mem_univ _)
  have hlocal := hstrong p hpI hfmin
  filter_upwards [hopen.mem_nhds hpI, hlocal] with y hyI hy
  change u (y : OnePoint M) = u (p : OnePoint M)
  calc
    u (y : OnePoint M) = f y := heq hyI
    _ = f p := by simpa only [Function.const_apply] using hy
    _ = u (p : OnePoint M) := (heq hpI).symm

end SteklovLean.CappedStrongMaximumFromPhysical

section AxiomCheck

/-- info: 'SteklovLean.CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMaxOn_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMaxOn_physical

/-- info: 'SteklovLean.CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMinOn_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMinOn_physical

end AxiomCheck
