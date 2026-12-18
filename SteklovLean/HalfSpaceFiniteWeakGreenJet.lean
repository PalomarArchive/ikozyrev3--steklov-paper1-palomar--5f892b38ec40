module

public import SteklovLean.HalfSpaceFiniteReflectionSeam
public import SteklovLean.HalfSpaceWeakFirstGreen

@[expose] public section

/-!
# Green traces generated from a compact finite weak jet

The finite reflection theorem asks for one-sided Green identities.  They do
not have to be carried through the elliptic bootstrap: the existing weak
first-order trace theorem reconstructs the boundary trace of every
nonterminal slot from that slot and its two children.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceFiniteWeakGreenJet

open WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionSeam
open HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- A compact finite weak jet on the open upper half-plane.  Only
nonterminal slots need compact support, because only those slots have a
boundary trace used by a Green link. -/
structure CompactUpperWeakFiniteJet (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) where
  memLp : ∀ directions, directions.length ≤ depth →
    MemLp (jet directions) 2 ν
  weak : ∀ directions (i : Fin 2), directions.length < depth →
    HasWeakLineDerivAtOn volume (jet directions) (jet (i :: directions))
      (coordinateAxis i) openUpperHalfPlane
  compact : ∀ directions, directions.length < depth →
    HasCompactSupport (upperHalfPlane.indicator (jet directions))

/-- Replace only the order-zero slot of a jet.  This is useful after a
relative cutoff: the local representative need agree with the physical
root only on the open half-plane, whereas the finite reflection endpoint
asks for literal equality of the displayed root functions. -/
def withRoot (root : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) :
    List (Fin 2) → CoordinatePlane → ℝ :=
  fun directions ↦ if directions = [] then root else jet directions

@[simp] theorem withRoot_nil (root : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) :
    withRoot root jet [] = root := by
  simp [withRoot]

@[simp] theorem withRoot_cons (root : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) (i : Fin 2)
    (directions : List (Fin 2)) :
    withRoot root jet (i :: directions) = jet (i :: directions) := by
  simp [withRoot]

theorem withRoot_of_ne (root : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    {directions : List (Fin 2)} (hdirections : directions ≠ []) :
    withRoot root jet directions = jet directions := by
  simp [withRoot, hdirections]

/-- A compact upper weak jet is unchanged by replacing its root with a
representative that agrees on the open half-plane.  Compact support of the
new root is stated separately because it is usually supplied directly by
the cutoff. -/
theorem CompactUpperWeakFiniteJet.withRoot
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : CompactUpperWeakFiniteJet depth jet)
    (root : CoordinatePlane → ℝ)
    (hroot : Set.EqOn (jet []) root openUpperHalfPlane)
    (hrootc : HasCompactSupport (upperHalfPlane.indicator root)) :
    CompactUpperWeakFiniteJet depth (withRoot root jet) where
  memLp directions hlength := by
    by_cases hdirections : directions = []
    · subst directions
      rw [withRoot_nil]
      have hae : jet [] =ᵐ[volume.restrict upperHalfPlane] root := by
        rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
        exact ae_restrict_of_forall_mem measurableSet_openUpperHalfPlane
          hroot
      exact (data.memLp [] (by simpa using hlength)).ae_eq hae
    · rw [withRoot_of_ne root jet hdirections]
      exact data.memLp directions hlength
  weak directions i hlength := by
    by_cases hdirections : directions = []
    · subst directions
      apply (data.weak [] i (by simpa using hlength)).congr_on
      · exact hroot
      · intro x hx
        simp [withRoot]
    · rw [withRoot_of_ne root jet hdirections, withRoot_cons]
      exact data.weak directions i hlength
  compact directions hlength := by
    by_cases hdirections : directions = []
    · subst directions
      simpa using hrootc
    · rw [withRoot_of_ne root jet hdirections]
      exact data.compact directions hlength

/-- Reconstruct all traces and Green formulas from the weak graph itself. -/
def CompactUpperWeakFiniteJet.toUpperGreenFiniteJet
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : CompactUpperWeakFiniteJet depth jet) :
    UpperGreenFiniteJet depth jet where
  trace directions := if h : directions.length < depth then
    weakTrace (data.memLp directions h.le)
      (fun i ↦ data.memLp (i :: directions) (by simp; omega))
      (fun i ↦ data.weak directions i h) (data.compact directions h)
    else 0
  memLp := data.memLp
  green directions i hlen φ hφ hφc := by
    simp only [dif_pos hlen]
    exact weakTrace_green (data.memLp directions hlen.le)
      (fun j ↦ data.memLp (j :: directions) (by simp; omega))
      (fun j ↦ data.weak directions j hlen)
      (data.compact directions hlen) i hφ hφc

end SteklovLean.HalfSpaceFiniteWeakGreenJet

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet.toUpperGreenFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet.toUpperGreenFiniteJet

/-- info: 'SteklovLean.HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet.withRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet.withRoot

end AxiomCheck
