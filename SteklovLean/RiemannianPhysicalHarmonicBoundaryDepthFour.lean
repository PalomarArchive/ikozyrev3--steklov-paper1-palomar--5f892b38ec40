module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthThreeH3

@[expose] public section

/-!
# Common local input for the depth-four reflected level

All eight depth-three states have local third-order jets.  This module makes
one simultaneous finite choice, shrinks the eight radii to a common positive
radius, and chooses one reflection cutoff for the sixteen depth-four
successors.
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
open RiemannianBoundaryJetRetainedEquation
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceUpperGreenGlobalWeakState
open VariableEllipticWeakJetState
open VariableEllipticWeakJetLevel VariableEllipticWeakJetLevelAssembly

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

/-- A simultaneous choice of the eight local finite jets produced at depth
three. -/
structure RootData.DepthThreeFiniteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) where
  radius : Fin 2 → Fin 2 → Fin 2 → ℝ
  H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ
  N : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ
  Q : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ
  radius_pos : ∀ parent k next, 0 < radius parent k next
  localJet : ∀ parent k next,
    let child := transportedState (D.state e c z parent k next)
    let K := closedBall (T z) (radius parent k next / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball (T z) (radius parent k next / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (H parent k next i))
        (K.indicator (N parent k next)) (K.indicator (Q parent k next)))
  symmetricJet : ∀ parent k next,
    SymmetricUpperWeakFiniteJet 3
      (ball (T z) (radius parent k next / 4) ∩ openUpperHalfPlane)

/-- The eight existential gains can be selected simultaneously. -/
theorem RootData.DepthThreePackage.exists_finiteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    Nonempty (RootData.DepthThreeFiniteJetFamily e c z D) := by
  classical
  choose r H N Q hr hlocal hsymm using
    fun parent k next ↦ D.exists_stateLocalFiniteJets e c z parent k next
  exact ⟨
    { radius := r
      H := H
      N := N
      Q := Q
      radius_pos := hr
      localJet := fun parent k next ↦ Classical.choice (hlocal parent k next)
      symmetricJet := fun parent k next ↦
        Classical.choice (hsymm parent k next) }⟩

/-- Explicit minimum of the eight local radii. -/
def RootData.DepthThreeFiniteJetFamily.commonRadius
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthThreeFiniteJetFamily e c z D) : ℝ :=
  min
    (min (min (F.radius 0 0 0) (F.radius 0 0 1))
      (min (F.radius 0 1 0) (F.radius 0 1 1)))
    (min (min (F.radius 1 0 0) (F.radius 1 0 1))
      (min (F.radius 1 1 0) (F.radius 1 1 1)))

theorem RootData.DepthThreeFiniteJetFamily.commonRadius_pos
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthThreeFiniteJetFamily e c z D) :
    0 < F.commonRadius := by
  simp only [RootData.DepthThreeFiniteJetFamily.commonRadius, lt_min_iff]
  exact ⟨⟨⟨F.radius_pos 0 0 0, F.radius_pos 0 0 1⟩,
    ⟨F.radius_pos 0 1 0, F.radius_pos 0 1 1⟩⟩,
    ⟨⟨F.radius_pos 1 0 0, F.radius_pos 1 0 1⟩,
      ⟨F.radius_pos 1 1 0, F.radius_pos 1 1 1⟩⟩⟩

theorem RootData.DepthThreeFiniteJetFamily.commonRadius_le
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthThreeFiniteJetFamily e c z D)
    (parent k next : Fin 2) : F.commonRadius ≤ F.radius parent k next := by
  fin_cases parent <;> fin_cases k <;> fin_cases next
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Restrict every selected jet to the common half-ball. -/
theorem RootData.DepthThreeFiniteJetFamily.commonLocalJet
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthThreeFiniteJetFamily e c z D)
    (parent k next : Fin 2) :
    let child := transportedState (D.state e c z parent k next)
    let K := closedBall (T z) (F.radius parent k next / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball (T z) (F.commonRadius / 4) ∩ openUpperHalfPlane)
      (boundaryJet child.value child.gradient child.hessian
        (fun i ↦ K.indicator (F.H parent k next i))
        (K.indicator (F.N parent k next))
        (K.indicator (F.Q parent k next))) := by
  dsimp only
  let J := F.localJet parent k next
  refine { memLp := J.memLp, weak := ?_ }
  intro directions i hlength
  apply (J.weak directions i hlength).restrict
  intro x hx
  exact ⟨Metric.ball_subset_ball
    (by gcongr; exact F.commonRadius_le e c z parent k next) hx.1, hx.2⟩

/-- One reflection cutoff and common physical core for the sixteen
depth-four successors. -/
structure RootData.DepthFourPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) where
  family : RootData.DepthThreeFiniteJetFamily e c z D
  cutoff : CoordinatePlane → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ∩ openUpperHalfPlane ⊆
    ball (T z) (family.commonRadius / 4) ∩ openUpperHalfPlane
  core : Set CoordinatePlane
  core_open : IsOpen core
  core_upper : core ⊆ openUpperHalfPlane
  core_parent : core ⊆ D.core
  carrier : Set CoordinatePlane
  carrier_open : IsOpen carrier
  center_mem_carrier : T z ∈ carrier
  carrier_upper : carrier ∩ openUpperHalfPlane ⊆ core
  cutoff_one : ∀ x ∈ core, cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

theorem RootData.DepthThreePackage.exists_depthFourPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    Nonempty (RootData.DepthFourPackage e c z D) := by
  obtain ⟨F⟩ := D.exists_finiteJetFamily e c z
  obtain ⟨χ, U, carrier, hχ, hχc, hχV, hU, hUupper,
      hUcarrier, hcarrier, hcenter, _hcarrierParent, hcarrierUpper,
      hχone⟩ :=
    exists_boundaryReflectionCutoffIn (T z) (F.commonRadius_pos e c z)
      D.carrier_open D.center_mem_carrier
  exact ⟨
    { family := F
      cutoff := χ
      cutoff_smooth := hχ
      cutoff_compact := hχc
      cutoff_support := hχV
      core := U
      core_open := hU
      core_upper := hUupper
      core_parent := fun x hx ↦ D.carrier_upper ⟨hUcarrier hx, hUupper hx⟩
      carrier := carrier
      carrier_open := hcarrier
      center_mem_carrier := hcenter
      carrier_upper := hcarrierUpper
      cutoff_one := hχone }⟩

/-- Reflected successor of the depth-three word `[next,k,parent]` in the
new direction `last`. -/
def RootData.DepthFourPackage.state
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  pairState (ofLocalUpperWeakFiniteJet
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support
    [last] (by norm_num))

/-- On the common plateau, the depth-four value is the selected derivative
of its depth-three parent. -/
theorem RootData.DepthFourPackage.state_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) {x : CoordinatePlane} (hx : x ∈ F.core) :
    (F.state e c z parent k next last).value (pairToArrow.symm x) =
      (transportedState (D.state e c z parent k next)).gradient last x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support
    [last] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (F.core_upper hx))
    (F.cutoff_one x hx)
  simpa [RootData.DepthFourPackage.state, pairState, boundaryJet] using H.1

/-- The depth-four gradient is the corresponding parent Hessian row. -/
theorem RootData.DepthFourPackage.state_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j : Fin 2) {x : CoordinatePlane} (hx : x ∈ F.core) :
    (F.state e c z parent k next last).gradient j (pairToArrow.symm x) =
      (transportedState (D.state e c z parent k next)).hessian last j x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support
    [last] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (F.core_upper hx))
    (F.cutoff_one x hx)
  simpa [RootData.DepthFourPackage.state, pairState, boundaryJet] using H.2.1 j

/-- The depth-four Hessian reads the selected next local slot. -/
theorem RootData.DepthFourPackage.state_hessian
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ F.core) :
    let K := closedBall (T z) (F.family.radius parent k next / 4) ∩
      upperHalfPlane
    (F.state e c z parent k next last).hessian j i (pairToArrow.symm x) =
      thirdComponent
        (fun q ↦ K.indicator (F.family.H parent k next q))
        (K.indicator (F.family.N parent k next))
        (K.indicator (F.family.Q parent k next)) last j i x := by
  dsimp only
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support
    [last] (by norm_num)
    (HalfSpaceWithinApprox.open_upper_subset (F.core_upper hx))
    (F.cutoff_one x hx)
  simpa [RootData.DepthFourPackage.state, pairState, boundaryJet] using H.2.2 j i

/-- Every depth-four state has compactly supported value. -/
theorem RootData.DepthFourPackage.state_value_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    HasCompactSupport (F.state e c z parent k next last).value := by
  have hc := ofLocalUpperWeakFiniteJet_value_hasCompactSupport
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support [last]
      (by norm_num)
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- Every depth-four state has compactly supported gradient. -/
theorem RootData.DepthFourPackage.state_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j : Fin 2) :
    HasCompactSupport ((F.state e c z parent k next last).gradient j) := by
  have hc := ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support [last]
      (by norm_num) j
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- Every depth-four state has compactly supported Hessian. -/
theorem RootData.DepthFourPackage.state_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j i : Fin 2) :
    HasCompactSupport ((F.state e c z parent k next last).hessian j i) := by
  have hc := ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport
    (F.family.commonLocalJet e c z parent k next)
    F.cutoff F.cutoff_smooth F.cutoff_compact F.cutoff_support [last]
      (by norm_num) j i
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- Canonical one-sided physical `H²` approximation of any depth-four
state. -/
def RootData.DepthFourPackage.interiorApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :=
  HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (transportedState (F.state e c z parent k next last))
    (transportedState_value_hasCompactSupport
      (F.state e c z parent k next last)
      (F.state_value_hasCompactSupport e c z parent k next last))

/-- The sixteen successors as a genuine word-length-four level. -/
def RootData.DepthFourPackage.level
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    VariableEllipticWeakJetLevel.Level volume (Basis.finTwoProd ℝ) 4 where
  state word := F.state e c z
    (DirectionWord.head (DirectionWord.tail (DirectionWord.tail
      (DirectionWord.tail word))))
    (DirectionWord.head (DirectionWord.tail (DirectionWord.tail word)))
    (DirectionWord.head (DirectionWord.tail word))
    (DirectionWord.head word)

/-- The depth-four states are the actual next layer of the absolute weak
gradient jet rooted at the original harmonic function. -/
def RootData.DepthFourPackage.rootGradientLevelData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    FiniteGradientLevelData 4 (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' F.core) := by
  let base := (D.rootGradientLevelData e c z).restrict
    (image_mono F.core_parent)
  have htop : ∀ j directions (hlength : directions.length = 4),
      ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' F.core →
        ((F.level e c z).state ⟨directions, hlength⟩).gradient j y =
          base.jetData.jet j directions y := by
    intro j directions hlength
    rcases directions with _ | ⟨last, tail⟩
    · simp at hlength
    · rcases tail with _ | ⟨next, rest⟩
      · simp at hlength
      · rcases rest with _ | ⟨k, older⟩
        · simp at hlength
        · rcases older with _ | ⟨parent, extra⟩
          · simp at hlength
          · have hextra : extra = [] := by
              apply List.eq_nil_of_length_eq_zero
              simpa using hlength
            subst extra
            let parentState := D.state e c z parent k next
            have hmixed : parentState.hessian last j =ᵐ[volume]
                parentState.hessian j last :=
              (parentState.second last j).unique
                (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
                  (Basis.finTwoProd ℝ) parentState.gradient
                    parentState.hessian parentState.first parentState.second
                    last j)
                ((parentState.hessian_memLp last j).locallyIntegrable
                  (by norm_num))
                ((parentState.hessian_memLp j last).locallyIntegrable
                  (by norm_num))
            filter_upwards [hmixed] with y hy
            intro hyU
            obtain ⟨x, hx, rfl⟩ := hyU
            change (F.state e c z parent k next last).gradient j
                (pairToArrow.symm x) = _
            rw [F.state_gradient e c z parent k next last j hx]
            change parentState.hessian last j (pairToArrow.symm x) = _
            rw [hy]
            change parentState.hessian j last (pairToArrow.symm x) =
              (D.rootGradientLevelData e c z).jetData.jet j
                [last, next, k, parent] (pairToArrow.symm x)
            rw [(D.rootGradientLevelData e c z).top_hessian_eq
              j last [next, k, parent] (by simp)]
            rfl
  let nextJet := base.jetData.succAE (F.level e c z).state htop
  exact
    { level := F.level e c z
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          base.jetData (F.level e c z).state j q tail hlength }

/-- Extending to depth four preserves every representative fixed by the
depth-three absolute jet. -/
theorem RootData.DepthFourPackage.rootGradientJet_eq_depthThree
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 4) :
    (F.rootGradientLevelData e c z).jetData.jet j directions =
      (D.rootGradientLevelData e c z).jetData.jet j directions := by
  let base := (D.rootGradientLevelData e c z).restrict
    (image_mono F.core_parent)
  change FiniteGradientJetData.extend base.jetData
      (F.level e c z).state j directions = _
  rw [FiniteGradientJetData.extend_of_length_le
    base.jetData (F.level e c z).state j directions hlength]
  rfl

/-- Every edge of the depth-four absolute root jet transports to the
physical core with the corresponding coordinate direction. -/
theorem RootData.DepthFourPackage.physicalRootGradientJet_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 4) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((F.rootGradientLevelData e c z).jetData.jet j directions ∘
        pairToArrow.symm)
      ((F.rootGradientLevelData e c z).jetData.jet j (q :: directions) ∘
        pairToArrow.symm)
      (coordinateAxis q) F.core := by
  have Hpair := (F.rootGradientLevelData e c z).jetData.weak
    q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.exists_depthFourPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.exists_depthFourPackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.state_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.state_hessian

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.rootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.rootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_weak

end AxiomCheck
