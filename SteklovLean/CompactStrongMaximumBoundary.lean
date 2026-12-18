module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

/-!
# Compact strong-maximum propagation to the boundary

This is the finite-puncture replacement for the older `OnePoint M`
topological assembly.  It is independent of the chosen compactification
carrier.  On a compact space, if every connected component meets a declared
boundary and every off-boundary global extremizer is locally constant, a
continuous function with zero boundary values must vanish identically.
-/

noncomputable section

open Set Filter Topology

namespace SteklovLean.CompactStrongMaximumBoundary

variable {X : Type*} [TopologicalSpace X]

/-- A global maximum propagates to the declared boundary through the
connected component of its maximizer. -/
theorem exists_boundary_value_eq_of_isMaxOn
    {u : X → ℝ} {bdry : Set X} (hu : Continuous u)
    (hcomponents : ∀ q : X, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hlocal : ∀ q : X, q ∉ bdry → IsMaxOn u univ q →
      u =ᶠ[𝓝 q] Function.const X (u q))
    (q : X) (hqmax : IsMaxOn u univ q) :
    ∃ b ∈ bdry, u b = u q := by
  by_contra hnone
  push Not at hnone
  let S : Set X := {x | u x = u q}
  have hSclosed : IsClosed S :=
    isClosed_eq hu continuous_const
  have hSopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro x hxS
    have hxnb : x ∉ bdry := by
      intro hxb
      exact hnone x hxb hxS
    have hxmax : IsMaxOn u univ x := by
      rw [isMaxOn_iff]
      intro y _
      rw [hxS]
      exact isMaxOn_iff.mp hqmax y (mem_univ y)
    filter_upwards [hlocal x hxnb hxmax] with y hy
    exact hy.trans hxS
  have hqS : q ∈ S := rfl
  obtain ⟨b, hbcomp, hbbdry⟩ := hcomponents q
  have hbS : b ∈ S := IsClopen.connectedComponent_subset
    (show IsClopen S from ⟨hSclosed, hSopen⟩) hqS hbcomp
  exact hnone b hbbdry hbS

/-- The corresponding propagation theorem for a global minimum. -/
theorem exists_boundary_value_eq_of_isMinOn
    {u : X → ℝ} {bdry : Set X} (hu : Continuous u)
    (hcomponents : ∀ q : X, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hlocal : ∀ q : X, q ∉ bdry → IsMinOn u univ q →
      u =ᶠ[𝓝 q] Function.const X (u q))
    (q : X) (hqmin : IsMinOn u univ q) :
    ∃ b ∈ bdry, u b = u q := by
  by_contra hnone
  push Not at hnone
  let S : Set X := {x | u x = u q}
  have hSclosed : IsClosed S :=
    isClosed_eq hu continuous_const
  have hSopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro x hxS
    have hxnb : x ∉ bdry := by
      intro hxb
      exact hnone x hxb hxS
    have hxmin : IsMinOn u univ x := by
      rw [isMinOn_iff]
      intro y _
      rw [hxS]
      exact isMinOn_iff.mp hqmin y (mem_univ y)
    filter_upwards [hlocal x hxnb hxmin] with y hy
    exact hy.trans hxS
  have hqS : q ∈ S := rfl
  obtain ⟨b, hbcomp, hbbdry⟩ := hcomponents q
  have hbS : b ∈ S := IsClopen.connectedComponent_subset
    (show IsClopen S from ⟨hSclosed, hSopen⟩) hqS hbcomp
  exact hnone b hbbdry hbS

/-- Compact zero-Dirichlet uniqueness from the local strong maximum and
minimum principles.  The analytic work is isolated in the two local
constancy hypotheses; this theorem supplies the global finite-puncture
topological argument. -/
theorem eq_zero_of_boundary
    [CompactSpace X] [Nonempty X]
    {u : X → ℝ} {bdry : Set X} (hu : Continuous u)
    (hcomponents : ∀ q : X, ∃ b ∈ connectedComponent q, b ∈ bdry)
    (hboundary : EqOn u 0 bdry)
    (hlocalMax : ∀ q : X, q ∉ bdry → IsMaxOn u univ q →
      u =ᶠ[𝓝 q] Function.const X (u q))
    (hlocalMin : ∀ q : X, q ∉ bdry → IsMinOn u univ q →
      u =ᶠ[𝓝 q] Function.const X (u q)) :
    u = 0 := by
  obtain ⟨qmax, -, hqmax⟩ := isCompact_univ.exists_isMaxOn
    univ_nonempty hu.continuousOn
  obtain ⟨bmax, hbmax, hbmaxeq⟩ :=
    exists_boundary_value_eq_of_isMaxOn hu hcomponents hlocalMax qmax hqmax
  have hqmax0 : u qmax = 0 := by
    rw [← hbmaxeq]
    exact hboundary hbmax
  obtain ⟨qmin, -, hqmin⟩ := isCompact_univ.exists_isMinOn
    univ_nonempty hu.continuousOn
  obtain ⟨bmin, hbmin, hbmineq⟩ :=
    exists_boundary_value_eq_of_isMinOn hu hcomponents hlocalMin qmin hqmin
  have hqmin0 : u qmin = 0 := by
    rw [← hbmineq]
    exact hboundary hbmin
  funext x
  have hxle : u x ≤ 0 := by
    rw [← hqmax0]
    exact isMaxOn_iff.mp hqmax x (mem_univ x)
  have hxge : 0 ≤ u x := by
    rw [← hqmin0]
    exact isMinOn_iff.mp hqmin x (mem_univ x)
  exact le_antisymm hxle hxge

end SteklovLean.CompactStrongMaximumBoundary

section AxiomCheck

open SteklovLean.CompactStrongMaximumBoundary

/-- info: 'SteklovLean.CompactStrongMaximumBoundary.eq_zero_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_boundary

end AxiomCheck
