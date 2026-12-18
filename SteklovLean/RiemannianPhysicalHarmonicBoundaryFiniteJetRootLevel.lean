module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetEquation

@[expose] public section

/-!
# Absolute root jet across the arbitrary boundary successor

The physical reflection step is constructed in function coordinates, while
the reusable finite-gradient tower is stored in pair coordinates.  This
module connects them at arbitrary depth.  Pulling every reflected child back
by `pairState` yields the genuine next `FiniteGradientLevelData`; mixed weak
uniqueness supplies the only index swap needed to identify the new child
gradient with the previous top Hessian slot.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open WeakDeriv
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open LinearWeakHarmonicTransport
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false

/-- Pull the complete physical successor level back to the pair coordinates
used by the absolute weak-gradient tower. -/
def BoundaryReflectionPackage.pairSuccessorLevel
    {n : ℕ} {pairLevel : Level volume (Basis.finTwoProd ℝ) n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n
      (transportedLevel pairLevel) center) :
    Level volume (Basis.finTwoProd ℝ) (n + 1) where
  state child := pairState
    (package.state (DirectionWord.tail child) (DirectionWord.head child))

/-- One arbitrary physical reflection extends the actual absolute gradient
tower by one level.  Previous representatives are kept by `succAE`; only the
new top Hessian layer comes from the reflected children. -/
def BoundaryReflectionPackage.succRootGradientLevelData
    {n : ℕ} {pairLevel : Level volume (Basis.finTwoProd ℝ) n}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane} {center : CoordinatePlane}
    (root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U))
    (hlevel : root.level = pairLevel)
    (package : BoundaryReflectionPackage n
      (transportedLevel pairLevel) center)
    (hcoreU : package.core ⊆ U) :
    FiniteGradientLevelData (n + 1) (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' package.core) := by
  let base := (root.relevel pairLevel hlevel).restrict (image_mono hcoreU)
  have htop : ∀ j directions (hlength : directions.length = n + 1),
      ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' package.core →
        (package.pairSuccessorLevel.state
          ⟨directions, hlength⟩).gradient j y =
          base.jetData.jet j directions y := by
    intro j directions hlength
    rcases directions with _ | ⟨k, tail⟩
    · simp at hlength
    · have htail : tail.length = n := by
        simp only [List.length_cons] at hlength
        omega
      let parentWord : DirectionWord n := ⟨tail, htail⟩
      let parent := pairLevel.state parentWord
      have hmixed : parent.hessian k j =ᵐ[volume]
          parent.hessian j k :=
        (parent.second k j).unique
          (mixedDerivative (Basis.finTwoProd ℝ) parent.gradient
            parent.hessian parent.first parent.second k j)
          ((parent.hessian_memLp k j).locallyIntegrable (by norm_num))
          ((parent.hessian_memLp j k).locallyIntegrable (by norm_num))
      filter_upwards [hmixed] with y hy
      intro hyCore
      obtain ⟨x, hx, rfl⟩ := hyCore
      change (package.state parentWord k).gradient j
          (pairToArrow (pairToArrow.symm x)) =
        base.jetData.jet j (k :: tail) (pairToArrow.symm x)
      rw [pairToArrow.apply_symm_apply]
      rw [package.state_gradient parentWord k j hx]
      change parent.hessian k j (pairToArrow.symm x) = _
      rw [hy]
      exact congrFun (base.top_hessian_eq j k tail htail).symm
        (pairToArrow.symm x)
  let nextJet := base.jetData.succAE
    package.pairSuccessorLevel.state htop
  exact
    { level := package.pairSuccessorLevel
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          base.jetData package.pairSuccessorLevel.state
            j q tail hlength }

/-- A physical reflection successor preserves every previously available
absolute root-gradient representative through the old top edge. -/
theorem BoundaryReflectionPackage.succRootGradientLevelData_jet_eq
    {n : ℕ} {pairLevel : Level volume (Basis.finTwoProd ℝ) n}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane} {center : CoordinatePlane}
    (root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U))
    (hlevel : root.level = pairLevel)
    (package : BoundaryReflectionPackage n
      (transportedLevel pairLevel) center)
    (hcoreU : package.core ⊆ U) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ n + 1) :
    (package.succRootGradientLevelData root hlevel hcoreU).jetData.jet
        j directions = root.jetData.jet j directions := by
  exact FiniteGradientJetData.extend_of_length_le
    ((root.relevel pairLevel hlevel).restrict (image_mono hcoreU)).jetData
    package.pairSuccessorLevel.state j directions hlength

/-- The top-gradient agreement used to construct the absolute successor is
retained as a public invariant.  Thus source semantics at the next order can
identify the parent gradient without reopening the concrete construction of
the preceding finite level. -/
theorem BoundaryReflectionPackage.succRootGradientLevelData_top_gradient_ae
    {n : ℕ} {pairLevel : Level volume (Basis.finTwoProd ℝ) n}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane} {center : CoordinatePlane}
    (root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U))
    (hlevel : root.level = pairLevel)
    (package : BoundaryReflectionPackage n
      (transportedLevel pairLevel) center)
    (hcoreU : package.core ⊆ U) (word : DirectionWord (n + 1))
    (j : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' package.core →
      (package.pairSuccessorLevel.state word).gradient j y =
        (package.succRootGradientLevelData root hlevel hcoreU).jetData.jet
          j word.1 y := by
  let base := (root.relevel pairLevel hlevel).restrict (image_mono hcoreU)
  obtain ⟨directions, hlength⟩ := word
  rcases directions with _ | ⟨k, tail⟩
  · simp at hlength
  · have htail : tail.length = n := by
      simp only [List.length_cons] at hlength
      omega
    let parentWord : DirectionWord n := ⟨tail, htail⟩
    let parent := pairLevel.state parentWord
    have hmixed : parent.hessian k j =ᵐ[volume]
        parent.hessian j k :=
      (parent.second k j).unique
        (mixedDerivative (Basis.finTwoProd ℝ) parent.gradient
          parent.hessian parent.first parent.second k j)
        ((parent.hessian_memLp k j).locallyIntegrable (by norm_num))
        ((parent.hessian_memLp j k).locallyIntegrable (by norm_num))
    filter_upwards [hmixed] with y hy
    intro hyCore
    obtain ⟨x, hx, rfl⟩ := hyCore
    change (package.state parentWord k).gradient j
        (pairToArrow (pairToArrow.symm x)) = _
    rw [pairToArrow.apply_symm_apply]
    rw [package.state_gradient parentWord k j hx]
    change parent.hessian k j (pairToArrow.symm x) = _
    rw [hy]
    change parent.hessian j k (pairToArrow.symm x) =
      FiniteGradientJetData.extend base.jetData
        package.pairSuccessorLevel.state j (k :: tail)
          (pairToArrow.symm x)
    rw [FiniteGradientJetData.extend_of_length_le _ _ _ _
      (le_of_eq hlength)]
    exact congrFun (base.top_hessian_eq j k tail htail).symm
      (pairToArrow.symm x)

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

/-- The physical gradient of every depth-four state is the corresponding
length-four slot of the absolute root jet.  Earlier source proofs established
this fact internally for one tuple; this word-independent form is the input
needed by the recursive source semantics. -/
theorem RootData.DepthFourPackage.physicalRootGradientJet_top_ae
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      (transportedState (F.state e c z parent k next last)).gradient j x =
        (F.rootGradientLevelData e c z).jetData.jet
          j [last, next, k, parent] (pairToArrow.symm x) := by
  let parentPair := D.state e c z parent k next
  have hmixed : parentPair.hessian last j =ᵐ[volume]
      parentPair.hessian j last :=
    (parentPair.second last j).unique
      (mixedDerivative (Basis.finTwoProd ℝ) parentPair.gradient
        parentPair.hessian parentPair.first parentPair.second last j)
      ((parentPair.hessian_memLp last j).locallyIntegrable (by norm_num))
      ((parentPair.hessian_memLp j last).locallyIntegrable (by norm_num))
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hpull := hp.quasiMeasurePreserving.ae hmixed
  filter_upwards [hpull] with x hx
  intro hxF
  change (F.state e c z parent k next last).gradient j
      (pairToArrow.symm x) = _
  rw [F.rootGradientJet_eq_depthThree e c z
    j [last, next, k, parent] (by simp)]
  rw [(D.rootGradientLevelData e c z).top_hessian_eq
    j last [next, k, parent] (by simp)]
  change (F.state e c z parent k next last).gradient j
      (pairToArrow.symm x) =
    parentPair.hessian j last (pairToArrow.symm x)
  rw [← hx]
  rw [F.state_gradient e c z parent k next last j hxF]
  rfl

/-- The reflected depth-five package is the genuine fifth absolute gradient
level rooted at the original harmonic state. -/
def RootData.DepthFourPackage.depthFiveRootGradientLevelData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) :
    FiniteGradientLevelData 5 (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' package.core) :=
  package.succRootGradientLevelData
    (F.rootGradientLevelData e c z) rfl hcore

/-- Passing to depth five preserves every absolute representative already
fixed through the depth-four top slice. -/
theorem RootData.DepthFourPackage.depthFiveRootGradientJet_eq_depthFour
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 5) :
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j directions =
      (F.rootGradientLevelData e c z).jetData.jet j directions := by
  let base := (F.rootGradientLevelData e c z).restrict
    (image_mono hcore)
  change FiniteGradientJetData.extend base.jetData
      package.pairSuccessorLevel.state j directions = _
  rw [FiniteGradientJetData.extend_of_length_le
    base.jetData package.pairSuccessorLevel.state j directions hlength]
  rfl

/-- On the new physical top level, every child gradient is represented by
the corresponding length-five slot of the absolute root jet. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_top_ae
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5)
    (j : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      (package.level.state word).gradient j x =
        (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
          j word.1 (pairToArrow.symm x) := by
  have Hpair := package.succRootGradientLevelData_top_gradient_ae
    (F.rootGradientLevelData e c z) rfl hcore word j
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hpull := hp.quasiMeasurePreserving.ae Hpair
  filter_upwards [hpull] with x hx
  intro hxCore
  have hxImage : pairToArrow.symm x ∈
      pairToArrow.symm '' package.core := ⟨x, hxCore, rfl⟩
  have h := hx hxImage
  change (package.state word.tail word.head).gradient j x = _
  simp only [BoundaryReflectionPackage.pairSuccessorLevel, pairState,
    Function.comp_apply, pairToArrow.apply_symm_apply] at h
  unfold RootData.DepthFourPackage.depthFiveRootGradientLevelData
  convert h using 1
  rfl

/-- Every edge of the depth-five absolute root jet transports back to the
physical core with the corresponding coordinate direction. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 5) :
    HasWeakLineDerivAtOnLocallyL2 volume
      ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j directions ∘ pairToArrow.symm)
      ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j (q :: directions) ∘ pairToArrow.symm)
      (coordinateAxis q) package.core := by
  have Hpair :=
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.weak
      q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData_jet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData_jet_eq

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData_top_gradient_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.succRootGradientLevelData_top_gradient_ae

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_top_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_top_ae

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveRootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveRootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_top_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_top_ae

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_weak

end AxiomCheck
