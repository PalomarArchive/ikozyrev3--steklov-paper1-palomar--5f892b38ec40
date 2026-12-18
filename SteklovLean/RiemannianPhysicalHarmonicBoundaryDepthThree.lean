module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthTwoH3

@[expose] public section

/-!
# Common local input for the depth-three reflected level

All four depth-two states now have local third-order jets, initially on
possibly different half-balls.  This module selects those witnesses as one
finite family and shrinks them to a single positive radius.  That common
domain is the geometric input for one cutoff and the eight reflected
depth-three successors.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpaceUpperGreenRetainedEquation
open VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open RiemannianBoundaryJetRetainedEquation

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- A simultaneous choice of the four local finite jets produced at depth
two.  The radii are allowed to differ at this stage. -/
structure RootData.DepthTwoFiniteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) where
  radius : Fin 2 → Fin 2 → ℝ
  H : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ
  N : Fin 2 → Fin 2 → CoordinatePlane → ℝ
  Q : Fin 2 → Fin 2 → CoordinatePlane → ℝ
  radius_pos : ∀ parent k, 0 < radius parent k
  localJet : ∀ parent k,
    let child := transportedState (P.state e c z parent k)
    let K := closedBall (T z) (radius parent k / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball (T z) (radius parent k / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (H parent k i))
        (K.indicator (N parent k)) (K.indicator (Q parent k)))
  symmetricJet : ∀ parent k,
    SymmetricUpperWeakFiniteJet 3
      (ball (T z) (radius parent k / 4) ∩ openUpperHalfPlane)

/-- The four existential local gains can be selected simultaneously because
the direction index set is finite. -/
theorem RootData.DepthTwoPackage.exists_finiteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    Nonempty (RootData.DepthTwoFiniteJetFamily e c z P) := by
  classical
  choose r H N Q hr hlocal hsymm using
    fun parent k ↦ P.exists_grandchildLocalFiniteJets e c z parent k
  exact ⟨
    { radius := r
      H := H
      N := N
      Q := Q
      radius_pos := hr
      localJet := fun parent k ↦ Classical.choice (hlocal parent k)
      symmetricJet := fun parent k ↦ Classical.choice (hsymm parent k) }⟩

/-- A concrete minimum of the four local radii. -/
def RootData.DepthTwoFiniteJetFamily.commonRadius
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (F : RootData.DepthTwoFiniteJetFamily e c z P) : ℝ :=
  min (min (F.radius 0 0) (F.radius 0 1))
    (min (F.radius 1 0) (F.radius 1 1))

theorem RootData.DepthTwoFiniteJetFamily.commonRadius_pos
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (F : RootData.DepthTwoFiniteJetFamily e c z P) :
    0 < F.commonRadius := by
  simp only [RootData.DepthTwoFiniteJetFamily.commonRadius, lt_min_iff]
  exact ⟨⟨F.radius_pos 0 0, F.radius_pos 0 1⟩,
    ⟨F.radius_pos 1 0, F.radius_pos 1 1⟩⟩

theorem RootData.DepthTwoFiniteJetFamily.commonRadius_le
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (F : RootData.DepthTwoFiniteJetFamily e c z P) (parent k : Fin 2) :
    F.commonRadius ≤ F.radius parent k := by
  fin_cases parent <;> fin_cases k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Restrict each selected jet to the single half-ball determined by the
minimum radius.  The representatives themselves are unchanged. -/
theorem RootData.DepthTwoFiniteJetFamily.commonLocalJet
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (F : RootData.DepthTwoFiniteJetFamily e c z P) (parent k : Fin 2) :
    let child := transportedState (P.state e c z parent k)
    let K := closedBall (T z) (F.radius parent k / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball (T z) (F.commonRadius / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (F.H parent k i))
        (K.indicator (F.N parent k)) (K.indicator (F.Q parent k))) := by
  dsimp only
  let J := F.localJet parent k
  refine
    { memLp := J.memLp
      weak := ?_ }
  intro directions i hlength
  apply (J.weak directions i hlength).restrict
  intro x hx
  exact ⟨Metric.ball_subset_ball
    (by gcongr; exact F.commonRadius_le e c z parent k) hx.1, hx.2⟩

/-- One common reflection cutoff for all four local depth-two jets. -/
structure RootData.DepthThreePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) where
  family : RootData.DepthTwoFiniteJetFamily e c z P
  cutoff : CoordinatePlane → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ∩ openUpperHalfPlane ⊆
    ball (T z) (family.commonRadius / 4) ∩ openUpperHalfPlane
  core : Set CoordinatePlane
  core_open : IsOpen core
  core_upper : core ⊆ openUpperHalfPlane
  core_parent : core ⊆ P.commonCore
  carrier : Set CoordinatePlane
  carrier_open : IsOpen carrier
  center_mem_carrier : T z ∈ carrier
  carrier_upper : carrier ∩ openUpperHalfPlane ⊆ core
  cutoff_one : ∀ x ∈ core, cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

theorem RootData.DepthTwoPackage.exists_depthThreePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    Nonempty (RootData.DepthThreePackage e c z P) := by
  obtain ⟨F⟩ := P.exists_finiteJetFamily e c z
  obtain ⟨χ, U, carrier, hχ, hχc, hχV, hU, hUupper,
      hUcarrier, hcarrier, hcenter, _hcarrierParent, hcarrierUpper,
      hχone⟩ :=
    exists_boundaryReflectionCutoffIn (T z) (F.commonRadius_pos e c z)
      P.commonCarrier_open P.center_mem_commonCarrier
  exact ⟨
    { family := F
      cutoff := χ
      cutoff_smooth := hχ
      cutoff_compact := hχc
      cutoff_support := hχV
      core := U
      core_open := hU
      core_upper := hUupper
      core_parent := fun x hx ↦
        P.commonCarrier_upper e c z ⟨hUcarrier hx, hUupper hx⟩
      carrier := carrier
      carrier_open := hcarrier
      center_mem_carrier := hcenter
      carrier_upper := hcarrierUpper
      cutoff_one := hχone }⟩

/-- The reflected successor of depth-two word `[k,parent]` in the new
direction `next`. -/
def RootData.DepthThreePackage.state
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    VariableEllipticWeakJetState.GlobalWeakH2State volume
      (Basis.finTwoProd ℝ) :=
  pairState (ofLocalUpperWeakFiniteJet
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support
    [next] (by norm_num))

/-- The eight reflected successors as a genuine word-length-three level. -/
def RootData.DepthThreePackage.level
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    VariableEllipticWeakJetLevel.Level volume (Basis.finTwoProd ℝ) 3 where
  state word := D.state e c z
    (DirectionWord.head (DirectionWord.tail (DirectionWord.tail word)))
    (DirectionWord.head (DirectionWord.tail word))
    (DirectionWord.head word)

/-- On the common plateau, a depth-three successor is the selected first
derivative of its depth-two parent. -/
theorem RootData.DepthThreePackage.state_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ D.core) :
    (D.state e c z parent k next).value (pairToArrow.symm x) =
      (transportedState (P.state e c z parent k)).gradient next x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support
    [next] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (D.core_upper hx))
    (D.cutoff_one x hx)
  simpa [RootData.DepthThreePackage.state, pairState, boundaryJet] using H.1

/-- The successor gradient is the corresponding Hessian row of its
depth-two parent. -/
theorem RootData.DepthThreePackage.state_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j : Fin 2) {x : CoordinatePlane} (hx : x ∈ D.core) :
    (D.state e c z parent k next).gradient j (pairToArrow.symm x) =
      (transportedState (P.state e c z parent k)).hessian next j x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support
    [next] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (D.core_upper hx))
    (D.cutoff_one x hx)
  simpa [RootData.DepthThreePackage.state, pairState, boundaryJet] using H.2.1 j

/-- The successor Hessian reads the selected fifth-order slot of the
depth-two parent jet on the same plateau. -/
theorem RootData.DepthThreePackage.state_hessian
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ D.core) :
    let K := closedBall (T z) (D.family.radius parent k / 4) ∩
      upperHalfPlane
    (D.state e c z parent k next).hessian j i (pairToArrow.symm x) =
      thirdComponent
        (fun q ↦ K.indicator (D.family.H parent k q))
        (K.indicator (D.family.N parent k))
        (K.indicator (D.family.Q parent k)) next j i x := by
  dsimp only
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support
    [next] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (D.core_upper hx))
    (D.cutoff_one x hx)
  simpa [RootData.DepthThreePackage.state, pairState, boundaryJet] using H.2.2 j i

/-- The eight successors form the actual next layer of the absolute weak
gradient jet rooted at the original harmonic state. -/
def RootData.DepthThreePackage.rootGradientLevelData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    FiniteGradientLevelData 3 (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' D.core) := by
  let base := (P.rootGradientLevelData e c z).restrict
    (image_mono D.core_parent)
  have htop : ∀ j directions (hlength : directions.length = 3),
      ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' D.core →
        ((D.level e c z).state ⟨directions, hlength⟩).gradient j y =
          base.jetData.jet j directions y := by
    intro j directions hlength
    rcases directions with _ | ⟨next, tail⟩
    · simp at hlength
    · rcases tail with _ | ⟨k, rest⟩
      · simp at hlength
      · rcases rest with _ | ⟨parent, extra⟩
        · simp at hlength
        · have hextra : extra = [] := by
            apply List.eq_nil_of_length_eq_zero
            simpa using hlength
          subst extra
          let parentState := P.state e c z parent k
          have hmixed : parentState.hessian next j =ᵐ[volume]
              parentState.hessian j next :=
            (parentState.second next j).unique
              (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
                (Basis.finTwoProd ℝ) parentState.gradient parentState.hessian
                  parentState.first parentState.second next j)
              ((parentState.hessian_memLp next j).locallyIntegrable
                (by norm_num))
              ((parentState.hessian_memLp j next).locallyIntegrable
                (by norm_num))
          filter_upwards [hmixed] with y hy
          intro hyU
          obtain ⟨x, hx, rfl⟩ := hyU
          change (D.state e c z parent k next).gradient j
              (pairToArrow.symm x) = _
          rw [D.state_gradient e c z parent k next j hx]
          change parentState.hessian next j (pairToArrow.symm x) = _
          rw [hy]
          change parentState.hessian j next (pairToArrow.symm x) =
            (P.rootGradientLevelData e c z).jetData.jet j
              [next, k, parent] (pairToArrow.symm x)
          rw [(P.rootGradientLevelData e c z).top_hessian_eq
            j next [k, parent] (by simp)]
          rfl
  let nextJet := base.jetData.succAE (D.level e c z).state htop
  exact
    { level := D.level e c z
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          base.jetData (D.level e c z).state j q tail hlength }

/-- Extending to depth three preserves every representative already fixed
by the depth-two absolute jet. -/
theorem RootData.DepthThreePackage.rootGradientJet_eq_depthTwo
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 3) :
    (D.rootGradientLevelData e c z).jetData.jet j directions =
      (P.rootGradientLevelData e c z).jetData.jet j directions := by
  let base := (P.rootGradientLevelData e c z).restrict
    (image_mono D.core_parent)
  change FiniteGradientJetData.extend base.jetData
      (D.level e c z).state j directions = _
  rw [FiniteGradientJetData.extend_of_length_le
    base.jetData (D.level e c z).state j directions hlength]
  rfl

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_finiteJetFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_finiteJetFamily

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoFiniteJetFamily.commonLocalJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoFiniteJetFamily.commonLocalJet

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_depthThreePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_depthThreePackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_value

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_gradient

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.rootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.rootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.rootGradientJet_eq_depthTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.rootGradientJet_eq_depthTwo

end AxiomCheck
