module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourH3

@[expose] public section

/-!
# Finite boundary-jet families at arbitrary depth

The first four physical levels selected their local `H³` witnesses and took
their common radius by explicitly enumerating all binary direction words.
This module removes that depth-dependent enumeration.  A finite family is
indexed by `DirectionWord n`; its common radius is the finite infimum over
all `2^n` words, and both ordered and symmetric weak jets restrict to the
resulting common half-ball.

The depth-four physical package is embedded into this interface.  Subsequent
successor constructions can therefore be stated for an arbitrary `n`
without introducing another tuple of `Fin 2` indices.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceBoundaryH3FiniteJet
open HalfSpaceLocalWeakFiniteJet HalfSpaceSymmetricWeakFiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open RiemannianBoundaryJetRetainedEquation
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Transport a complete pair-coordinate level to the physical arrow
coordinates used by the boundary `H³` estimates. -/
def transportedLevel {n : ℕ}
    (level : Level volume (Basis.finTwoProd ℝ) n) :
    Level volume coordinateAxis n where
  state word := transportedState (level.state word)

/-- Simultaneously selected local third-order boundary jets for all words of
one arbitrary finite level.  The representatives may initially live on
different half-balls. -/
structure BoundaryFiniteJetFamily (n : ℕ)
    (level : Level volume coordinateAxis n) (center : CoordinatePlane) where
  radius : DirectionWord n → ℝ
  H : DirectionWord n → Fin 2 → CoordinatePlane → ℝ
  N : DirectionWord n → CoordinatePlane → ℝ
  Q : DirectionWord n → CoordinatePlane → ℝ
  radius_pos : ∀ word, 0 < radius word
  localJet : ∀ word,
    let child := level.state word
    let K := closedBall center (radius word / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball center (radius word / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (H word i))
        (K.indicator (N word)) (K.indicator (Q word)))
  symmetricJet : ∀ word,
    SymmetricUpperWeakFiniteJet 3
      (ball center (radius word / 4) ∩ openUpperHalfPlane)

namespace BoundaryFiniteJetFamily

/-- Every binary direction level is nonempty; the all-tangential word is a
canonical witness. -/
def tangentialWord (n : ℕ) : DirectionWord n :=
  ⟨List.replicate n (1 : Fin 2), by simp⟩

/-- The common radius is the minimum over the finite set of all words. -/
def commonRadius {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center) : ℝ :=
  Finset.univ.inf' ⟨tangentialWord n, Finset.mem_univ _⟩ family.radius

theorem commonRadius_pos {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center) :
    0 < family.commonRadius := by
  rw [commonRadius]
  apply (Finset.lt_inf'_iff _).2
  exact fun word _ ↦ family.radius_pos word

theorem commonRadius_le {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center)
    (word : DirectionWord n) :
    family.commonRadius ≤ family.radius word := by
  rw [commonRadius]
  exact Finset.inf'_le _ (Finset.mem_univ word)

/-- Restrict every ordered local jet to the single half-ball determined by
the finite common radius.  No representative is changed. -/
theorem commonLocalJet {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center)
    (word : DirectionWord n) :
    let child := level.state word
    let K := closedBall center (family.radius word / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball center (family.commonRadius / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (family.H word i))
        (K.indicator (family.N word)) (K.indicator (family.Q word))) := by
  dsimp only
  let jet := family.localJet word
  refine { memLp := jet.memLp, weak := ?_ }
  intro directions i hlength
  apply (jet.weak directions i hlength).restrict
  intro x hx
  exact ⟨ball_subset_ball (by
    gcongr
    exact family.commonRadius_le word) hx.1, hx.2⟩

/-- The symmetric jet family restricts to the same common half-ball. -/
def commonSymmetricJet {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center)
    (word : DirectionWord n) :
    SymmetricUpperWeakFiniteJet 3
      (ball center (family.commonRadius / 4) ∩ openUpperHalfPlane) := by
  let jet := family.symmetricJet word
  refine
    { slot := jet.slot
      memLp := jet.memLp
      tangent := ?_
      normal := ?_ }
  · intro m hm k
    apply (jet.tangent m hm k).restrict
    intro x hx
    exact ⟨ball_subset_ball (by
      gcongr
      exact family.commonRadius_le word) hx.1, hx.2⟩
  · intro m hm k
    apply (jet.normal m hm k).restrict
    intro x hx
    exact ⟨ball_subset_ball (by
      gcongr
      exact family.commonRadius_le word) hx.1, hx.2⟩

end BoundaryFiniteJetFamily

/-- One simultaneous boundary reflection of an arbitrary finite level.  The
cutoff and its two nested plateau domains are shared by every word. -/
structure BoundaryReflectionPackage (n : ℕ)
    (level : Level volume coordinateAxis n) (center : CoordinatePlane) where
  family : BoundaryFiniteJetFamily n level center
  cutoff : CoordinatePlane → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ∩ openUpperHalfPlane ⊆
    ball center (family.commonRadius / 4) ∩ openUpperHalfPlane
  core : Set CoordinatePlane
  core_open : IsOpen core
  core_upper : core ⊆ openUpperHalfPlane
  carrier : Set CoordinatePlane
  carrier_open : IsOpen carrier
  center_mem_carrier : center ∈ carrier
  carrier_upper : carrier ∩ openUpperHalfPlane ⊆ core
  cutoff_one : ∀ x ∈ core, cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

namespace BoundaryReflectionPackage

/-- The arbitrary finite family admits a common reflection cutoff inside any
prescribed seam-crossing open carrier. -/
theorem nonemptyWithin {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center)
    {W : Set CoordinatePlane} (hW : IsOpen W) (hcenter : center ∈ W) :
    Nonempty { package : BoundaryReflectionPackage n level center //
      package.core ⊆ W } := by
  obtain ⟨chi, U, V, hchi, hchic, hchis, hU, hUupper, _hUW,
      hV, hcenterV, _hVW, hVupper, hchione⟩ :=
    exists_boundaryReflectionCutoffIn center family.commonRadius_pos hW hcenter
  exact ⟨⟨
    { family := family
      cutoff := chi
      cutoff_smooth := hchi
      cutoff_compact := hchic
      cutoff_support := hchis
      core := U
      core_open := hU
      core_upper := hUupper
      carrier := V
      carrier_open := hV
      center_mem_carrier := hcenterV
      carrier_upper := hVupper
      cutoff_one := hchione }, _hUW⟩⟩

/-- Compatibility projection when the retained inclusion in the prescribed
carrier is not needed by the caller. -/
theorem nonempty {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (family : BoundaryFiniteJetFamily n level center)
    {W : Set CoordinatePlane} (hW : IsOpen W) (hcenter : center ∈ W) :
    Nonempty (BoundaryReflectionPackage n level center) := by
  obtain ⟨package, _⟩ := nonemptyWithin family hW hcenter
  exact ⟨package⟩

/-- Reflected child of an arbitrary parent word in one new coordinate
direction. -/
def state {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k : Fin 2) :
    GlobalWeakH2State volume coordinateAxis :=
  ofLocalUpperWeakFiniteJet
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num)

/-- All reflected children form the genuine next word-indexed level. -/
def level {n : ℕ} {parent : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n parent center) :
    Level volume coordinateAxis (n + 1) where
  state child := package.state (DirectionWord.tail child)
    (DirectionWord.head child)

theorem state_value_hasCompactSupport {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k : Fin 2) :
    HasCompactSupport (package.state word k).value :=
  ofLocalUpperWeakFiniteJet_value_hasCompactSupport
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num)

theorem state_gradient_hasCompactSupport {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j : Fin 2) :
    HasCompactSupport ((package.state word k).gradient j) :=
  ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num) j

theorem state_hessian_hasCompactSupport {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j i : Fin 2) :
    HasCompactSupport ((package.state word k).hessian j i) :=
  ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num) j i

/-- On the common core the reflected value is the chosen first derivative
of its parent state. -/
theorem state_value {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ package.core) :
    (package.state word k).value x = (level.state word).gradient k x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx))
    (package.cutoff_one x hx)
  simpa [state, boundaryJet] using H.1

/-- On the common core the reflected gradient is the selected parent
Hessian row. -/
theorem state_gradient {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ package.core) :
    (package.state word k).gradient j x =
      (level.state word).hessian k j x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx))
    (package.cutoff_one x hx)
  simpa [state, boundaryJet] using H.2.1 j

/-- On the common core the child Hessian reads the selected third-order
slot of the parent's local finite jet. -/
theorem state_hessian {n : ℕ}
    {level : Level volume coordinateAxis n} {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j i : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ package.core) :
    let K := closedBall center (package.family.radius word / 4) ∩
      upperHalfPlane
    (package.state word k).hessian j i x =
      thirdComponent
        (fun q ↦ K.indicator (package.family.H word q))
        (K.indicator (package.family.N word))
        (K.indicator (package.family.Q word)) k j i x := by
  dsimp only
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (package.family.commonLocalJet word)
    package.cutoff package.cutoff_smooth package.cutoff_compact
    package.cutoff_support [k] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx))
    (package.cutoff_one x hx)
  simpa [state, boundaryJet] using H.2.2 j i

end BoundaryReflectionPackage

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The fully closed physical depth-four level is an instance of the
arbitrary finite-family interface.  Tuple indexing occurs only in this
compatibility proof; all later constructions can use `DirectionWord 4`. -/
theorem RootData.DepthFourPackage.exists_boundaryFiniteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    Nonempty (BoundaryFiniteJetFamily 4
      (transportedLevel (F.level e c z)) (T z)) := by
  classical
  let parent : DirectionWord 4 → Fin 2 := fun word ↦
    DirectionWord.head (DirectionWord.tail (DirectionWord.tail
      (DirectionWord.tail word)))
  let k : DirectionWord 4 → Fin 2 := fun word ↦
    DirectionWord.head (DirectionWord.tail (DirectionWord.tail word))
  let next : DirectionWord 4 → Fin 2 := fun word ↦
    DirectionWord.head (DirectionWord.tail word)
  let last : DirectionWord 4 → Fin 2 := DirectionWord.head
  choose r H N Q hr hlocal hsymm using fun word ↦
    F.exists_stateLocalFiniteJets e c z
      (parent word) (k word) (next word) (last word)
  exact ⟨
    { radius := r
      H := H
      N := N
      Q := Q
      radius_pos := hr
      localJet := fun word ↦ by
        simpa [transportedLevel, RootData.DepthFourPackage.level,
          parent, k, next, last] using Classical.choice (hlocal word)
      symmetricJet := fun word ↦ Classical.choice (hsymm word) }⟩

/-- The first use of the arbitrary-depth successor: the closed physical
depth-four family produces, with one common cutoff, all thirty-two genuine
global weak `H²` states of depth five.  No five-index enumeration occurs in
the statement or construction. -/
theorem RootData.DepthFourPackage.exists_depthFiveReflectionPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    Nonempty (BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z)) := by
  obtain ⟨family⟩ := F.exists_boundaryFiniteJetFamily e c z
  exact BoundaryReflectionPackage.nonempty family
    F.carrier_open F.center_mem_carrier

/-- Strengthened depth-five constructor retaining the inclusion of the new
equation core in the depth-four physical core. -/
theorem RootData.DepthFourPackage.exists_depthFiveReflectionPackageWithCore
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    Nonempty { package : BoundaryReflectionPackage 4
        (transportedLevel (F.level e c z)) (T z) //
      package.core ⊆ F.core } := by
  obtain ⟨family⟩ := F.exists_boundaryFiniteJetFamily e c z
  obtain ⟨package, hcarrier⟩ := BoundaryReflectionPackage.nonemptyWithin
    family F.carrier_open F.center_mem_carrier
  exact ⟨⟨package, fun x hx ↦
    F.carrier_upper ⟨hcarrier hx, package.core_upper hx⟩⟩⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryFiniteJetFamily.commonRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryFiniteJetFamily.commonRadius_pos

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_boundaryFiniteJetFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_boundaryFiniteJetFamily

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackageWithCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackageWithCore

end AxiomCheck
