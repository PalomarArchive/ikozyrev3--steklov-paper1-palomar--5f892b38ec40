module

public import SteklovLean.HalfSpaceLocalWeakFiniteJet
public import SteklovLean.VariableEllipticWeakJetState

@[expose] public section

/-!
# Reflected finite boundary jets as global weak H² states

The boundary bootstrap stores genuine one-sided finite Green jets.  The
variable-coefficient differentiated-equation API stores a whole-plane weak
`H²` state.  Finite reflection cancels the boundary terms in every Green
link, so any node with two remaining derivative levels canonically gives
such a state.  This bridge retains the physical boundary germ; it does not
insert an interior cutoff separated from the seam.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceUpperGreenGlobalWeakState

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionExtension HalfSpaceFiniteReflectionSeam
open HalfSpaceFiniteWeakGreenJet
open HalfSpaceLocalWeakFiniteJet
open WeakCompactLinearExpression.CompactLinearExpr
open VariableEllipticWeakJetState

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- A node of a finite upper Green jet, with two derivative levels still
available, is a genuine whole-plane weak `H²` state after the canonical
finite reflection. -/
def ofUpperGreenFiniteJet
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) :
    GlobalWeakH2State volume coordinateAxis where
  value := extendJet depth jet directions
  gradient := fun j ↦ extendJet depth jet (j :: directions)
  hessian := fun j i ↦ extendJet depth jet (i :: j :: directions)
  value_memLp :=
    memLp_reflectedExtension depth (normalMultiplicity directions)
      (data.memLp directions (by omega))
  gradient_memLp := fun j ↦
    memLp_reflectedExtension depth (normalMultiplicity (j :: directions))
      (data.memLp (j :: directions) (by simp; omega))
  hessian_memLp := fun j i ↦
    memLp_reflectedExtension depth
      (normalMultiplicity (i :: j :: directions))
      (data.memLp (i :: j :: directions) (by simp; omega))
  first := fun i ↦ global_weak_link data directions i (by omega)
  second := fun j i ↦
    global_weak_link data (j :: directions) i (by simp; omega)

@[simp] theorem ofUpperGreenFiniteJet_value
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) :
    (ofUpperGreenFiniteJet data directions hlen).value =
      extendJet depth jet directions := rfl

@[simp] theorem ofUpperGreenFiniteJet_gradient
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) (j : Fin 2) :
    (ofUpperGreenFiniteJet data directions hlen).gradient j =
      extendJet depth jet (j :: directions) := rfl

@[simp] theorem ofUpperGreenFiniteJet_hessian
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) (j i : Fin 2) :
    (ofUpperGreenFiniteJet data directions hlen).hessian j i =
      extendJet depth jet (i :: j :: directions) := rfl

/-- On the physical closed half-plane the reflected state reads the original
one-sided jet literally in every stored slot. -/
theorem ofUpperGreenFiniteJet_eq_on_upper
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (ofUpperGreenFiniteJet data directions hlen).value x =
        jet directions x ∧
      (∀ j, (ofUpperGreenFiniteJet data directions hlen).gradient j x =
        jet (j :: directions) x) ∧
      ∀ j i, (ofUpperGreenFiniteJet data directions hlen).hessian j i x =
        jet (i :: j :: directions) x := by
  refine ⟨extendJet_of_mem_upper depth jet directions hx, ?_, ?_⟩
  · intro j
    exact extendJet_of_mem_upper depth jet (j :: directions) hx
  · intro j i
    exact extendJet_of_mem_upper depth jet (i :: j :: directions) hx

/-- The compact local-jet endpoint can be consumed directly: its canonical
Green traces are reconstructed first, and then the same seam-preserving
reflection produces the global weak state. -/
def ofCompactUpperWeakFiniteJet
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : CompactUpperWeakFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) :
    GlobalWeakH2State volume coordinateAxis :=
  ofUpperGreenFiniteJet data.toUpperGreenFiniteJet directions hlen

/-- The directly converted compact jet also retains every stored physical
upper-half-plane slot literally. -/
theorem ofCompactUpperWeakFiniteJet_eq_on_upper
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : CompactUpperWeakFiniteJet depth jet)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (ofCompactUpperWeakFiniteJet data directions hlen).value x =
        jet directions x ∧
      (∀ j, (ofCompactUpperWeakFiniteJet data directions hlen).gradient j x =
        jet (j :: directions) x) ∧
      ∀ j i, (ofCompactUpperWeakFiniteJet data directions hlen).hessian j i x =
        jet (i :: j :: directions) x :=
  ofUpperGreenFiniteJet_eq_on_upper data.toUpperGreenFiniteJet
    directions hlen hx

/-- A local one-sided weak jet whose localization cutoff may cross the
physical boundary yields reflected global weak states for all nodes with two
remaining levels. Only the upper support of the cutoff is required to lie in
the local PDE domain. -/
def ofLocalUpperWeakFiniteJet
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) :
    GlobalWeakH2State volume coordinateAxis :=
  ofCompactUpperWeakFiniteJet
    (data.toCompact chi hchi hchic hchiV) directions hlen

/-- A state obtained from a cutoff local jet has a compactly supported
scalar representative after finite reflection. -/
theorem ofLocalUpperWeakFiniteJet_value_hasCompactSupport
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) :
    HasCompactSupport
      (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen).value := by
  apply extendJet_hasCompactSupport
  exact localizedJet_hasCompactSupport chi hchi hchic jet directions

/-- The two reflected first slots inherit compact support from the same
localization cutoff. -/
theorem ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) (j : Fin 2) :
    HasCompactSupport
      ((ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen).gradient j) := by
  apply extendJet_hasCompactSupport
  exact localizedJet_hasCompactSupport chi hchi hchic jet (j :: directions)

/-- All four reflected Hessian slots inherit compact support from the same
localization cutoff. -/
theorem ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth) (j i : Fin 2) :
    HasCompactSupport
      ((ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen).hessian j i) := by
  apply extendJet_hasCompactSupport
  exact localizedJet_hasCompactSupport chi hchi hchic jet (i :: j :: directions)

/-- On the physical side, the state constructed from a local jet is exactly
the corresponding Leibniz-localized jet in every stored slot. -/
theorem ofLocalUpperWeakFiniteJet_eq_on_upper
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen).value x =
        localizedJet chi jet directions x ∧
      (∀ j, (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen).gradient j x =
        localizedJet chi jet (j :: directions) x) ∧
      ∀ j i, (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen).hessian j i x =
        localizedJet chi jet (i :: j :: directions) x :=
  ofCompactUpperWeakFiniteJet_eq_on_upper
    (data.toCompact chi hchi hchic hchiV) directions hlen hx

/-- On a cutoff plateau, the reflected state reads the unlocalized physical
jet itself. This is the equality used to transfer the physical divergence
equation to the global weak state on a smaller upper domain. -/
theorem ofLocalUpperWeakFiniteJet_eq_on_plateau
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane)
    (hplateau : chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen).value x =
        jet directions x ∧
      (∀ j, (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen).gradient j x =
        jet (j :: directions) x) ∧
      ∀ j i, (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen).hessian j i x =
        jet (i :: j :: directions) x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_upper data chi hchi hchic
    hchiV directions hlen hx
  refine ⟨H.1.trans ?_, ?_, ?_⟩
  · exact eval_cutoffJetExpression_eq_of_eventually_one
      chi jet coordinateAxis directions.reverse hplateau |>.trans (by simp)
  · intro j
    exact (H.2.1 j).trans
      (eval_cutoffJetExpression_eq_of_eventually_one
        chi jet coordinateAxis (j :: directions).reverse hplateau |>.trans
          (by simp))
  · intro j i
    exact (H.2.2 j i).trans
      (eval_cutoffJetExpression_eq_of_eventually_one
        chi jet coordinateAxis (i :: j :: directions).reverse hplateau |>.trans
          (by simp))

end SteklovLean.HalfSpaceUpperGreenGlobalWeakState

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofUpperGreenFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofUpperGreenFiniteJet

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofUpperGreenFiniteJet_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofUpperGreenFiniteJet_eq_on_upper

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofCompactUpperWeakFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofCompactUpperWeakFiniteJet

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofCompactUpperWeakFiniteJet_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofCompactUpperWeakFiniteJet_eq_on_upper

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_eq_on_upper

/-- info: 'SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_eq_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenGlobalWeakState.ofLocalUpperWeakFiniteJet_eq_on_plateau

end AxiomCheck
