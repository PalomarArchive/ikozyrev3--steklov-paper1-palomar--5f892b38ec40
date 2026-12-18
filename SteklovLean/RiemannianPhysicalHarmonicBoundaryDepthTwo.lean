module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryNormalGrandchild
public import SteklovLean.VariableEllipticWeakJetLevel

@[expose] public section

/-!
# The complete reflected boundary level of depth two

The normal and tangential first-derivative parents now both have complete
local `H³` gains.  Their four reflected children are assembled here into one
actual pair-coordinate weak `H²` level indexed by direction words of length
two.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open FullChartAffineWeakJet AffineHaarWeakTransport
open WeakSmoothLinearExpression
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel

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

/-- Both first-derivative parents and all four of their reflected successors. -/
structure RootData.DepthTwoPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) where
  normal : data.NormalGrandchildPackage
  tangential : data.TangentialGrandchildPackage

/-- Common strict-upper core on which both parent branches and all four
successors have their physical readings. -/
def RootData.DepthTwoPackage.commonCore
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : Set CoordinatePlane :=
  P.normal.core ∩ P.tangential.core

theorem RootData.DepthTwoPackage.commonCore_open
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : IsOpen P.commonCore :=
  P.normal.core_open.inter P.tangential.core_open

theorem RootData.DepthTwoPackage.commonCore_parent
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : P.commonCore ⊆ data.core :=
  fun _ hx ↦ P.normal.core_parent hx.1

/-- Seam-crossing neighborhood shared by the two independently localized
parent branches. -/
def RootData.DepthTwoPackage.commonCarrier
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : Set CoordinatePlane :=
  P.normal.carrier ∩ P.tangential.carrier

theorem RootData.DepthTwoPackage.commonCarrier_open
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : IsOpen P.commonCarrier :=
  P.normal.carrier_open.inter P.tangential.carrier_open

theorem RootData.DepthTwoPackage.center_mem_commonCarrier
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    affine (coordinateFrame e) (-coordinateFrame e z) z ∈ P.commonCarrier :=
  ⟨P.normal.center_mem_carrier, P.tangential.center_mem_carrier⟩

theorem RootData.DepthTwoPackage.commonCarrier_upper
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    P.commonCarrier ∩ openUpperHalfPlane ⊆ P.commonCore := by
  intro x hx
  exact ⟨P.normal.carrier_upper ⟨hx.1.1, hx.2⟩,
    P.tangential.carrier_upper ⟨hx.1.2, hx.2⟩⟩

/-- Select the reflected successor of parent `parent` in direction `k`. -/
def RootData.DepthTwoPackage.state
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  Fin.cases (P.normal.state e c z k)
    (fun _ ↦ P.tangential.state e c z k) parent

/-- Every selected grandchild has the compact support needed by the
canonical inward `H²` approximation. -/
theorem RootData.DepthTwoPackage.state_value_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    HasCompactSupport (P.state e c z parent k).value := by
  fin_cases parent
  · exact P.normal.state_value_hasCompactSupport e c z k
  · exact P.tangential.state_value_hasCompactSupport e c z k

theorem RootData.DepthTwoPackage.state_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j : Fin 2) :
    HasCompactSupport ((P.state e c z parent k).gradient j) := by
  fin_cases parent
  · exact P.normal.state_gradient_hasCompactSupport e c z k j
  · exact P.tangential.state_gradient_hasCompactSupport e c z k j

theorem RootData.DepthTwoPackage.state_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j i : Fin 2) :
    HasCompactSupport ((P.state e c z parent k).hessian j i) := by
  fin_cases parent
  · exact P.normal.state_hessian_hasCompactSupport e c z k j i
  · exact P.tangential.state_hessian_hasCompactSupport e c z k j i

/-- One compact set contains the odd tangential first jet of a selected
grandchild. -/
theorem RootData.DepthTwoPackage.exists_grandchildTangentialOddSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    let child := transportedState (P.state e c z parent k)
    ∃ K : Set CoordinatePlane, IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        HalfSpaceDirichletOddExtension.oddExtendValue
            (child.gradient 1) x = 0 ∧
          ∀ j, HalfSpaceDirichletOddExtension.oddExtendFirst
            (fun i ↦ child.hessian 1 i) j x = 0 := by
  dsimp only
  let child := transportedState (P.state e c z parent k)
  let V := HalfSpaceDirichletOddExtension.oddExtendValue (child.gradient 1)
  let D := HalfSpaceDirichletOddExtension.oddExtendFirst
    (fun i ↦ child.hessian 1 i)
  have hV : HasCompactSupport V :=
    HalfSpaceDirichletOddExtension.oddExtendValue_hasCompactSupport
      (transportedState_gradient_hasCompactSupport
        (P.state e c z parent k)
        (P.state_gradient_hasCompactSupport e c z parent k) 1)
  have hD (j : Fin 2) : HasCompactSupport (D j) :=
    HalfSpaceDirichletOddExtension.oddExtendFirst_hasCompactSupport
      (fun i ↦ transportedState_hessian_hasCompactSupport
        (P.state e c z parent k)
        (P.state_hessian_hasCompactSupport e c z parent k) 1 i) j
  let K := tsupport V ∪ tsupport (D 0) ∪ tsupport (D 1)
  have hK : IsCompact K := (hV.union (hD 0)).union (hD 1)
  refine ⟨K, hK, .of_forall fun x hx ↦ ?_⟩
  have hxV : x ∉ tsupport V := fun hmem ↦ hx (Or.inl (Or.inl hmem))
  have hxD0 : x ∉ tsupport (D 0) := fun hmem ↦ hx (Or.inl (Or.inr hmem))
  have hxD1 : x ∉ tsupport (D 1) := fun hmem ↦ hx (Or.inr hmem)
  refine ⟨image_eq_zero_of_notMem_tsupport hxV, ?_⟩
  intro j
  fin_cases j
  · exact image_eq_zero_of_notMem_tsupport hxD0
  · exact image_eq_zero_of_notMem_tsupport hxD1

/-- Canonical one-sided `H²` approximation of any retained grandchild in
physical arrow coordinates. -/
def RootData.DepthTwoPackage.grandchildInteriorApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :=
  HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (transportedState (P.state e c z parent k))
    (transportedState_value_hasCompactSupport
      (P.state e c z parent k)
      (P.state_value_hasCompactSupport e c z parent k))

/-- The pure tangential grandchild of the tangential parent retains
homogeneous Dirichlet data.  This is the unique depth-two state to which the
next zero-trace boundary energy step is applied directly. -/
theorem RootData.DepthTwoPackage.tangentialTangentialGrandchild_valueTrace_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    valueTrace (P.grandchildInteriorApprox e c z 1 1) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
  let base := RootData.reflectedChildInteriorApprox e c z data 1
  let Q := toUpperGreenW22Data base
  let Qchi := HalfSpaceGreenCompactCutoff.of_compact Q P.tangential.cutoff
    P.tangential.cutoff_smooth P.tangential.cutoff_compact
  have htrace :
      valueTrace (P.grandchildInteriorApprox e c z 1 1) =ᵐ[volume]
        Qchi.firstTrace 1 := by
    have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      ((toUpperGreenW22Data
        (P.grandchildInteriorApprox e c z 1 1)).valueTrace_memLp)
      (Qchi.firstTrace_memLp 1)
      (fun φ hφ hφc ↦ by
        have hgreen := (toUpperGreenW22Data
          (P.grandchildInteriorApprox e c z 1 1)).firstGreen
            0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      (fun φ hφ hφc ↦ by
        have hgreen := Qchi.secondGreen 1 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      isOpen_univ
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          P.tangential.localJet P.tangential.cutoff
          P.tangential.cutoff_smooth P.tangential.cutoff_compact
          P.tangential.cutoff_support [1] (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet P.tangential.localJet
          P.tangential.cutoff P.tangential.cutoff_smooth
          P.tangential.cutoff_compact P.tangential.cutoff_support [1]
          (by norm_num)).value (pairToArrow (pairToArrow.symm x)) =
            HalfSpaceGreenMultiplier.mulFirst P.tangential.cutoff
              data.tangentialChild.value data.tangentialChild.gradient 1 x
        rw [pairToArrow.apply_symm_apply, H.1,
          localizedJet_boundaryJet_tangential])
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          P.tangential.localJet P.tangential.cutoff
          P.tangential.cutoff_smooth P.tangential.cutoff_compact
          P.tangential.cutoff_support [1] (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet P.tangential.localJet
          P.tangential.cutoff P.tangential.cutoff_smooth
          P.tangential.cutoff_compact P.tangential.cutoff_support [1]
          (by norm_num)).gradient 0
            (pairToArrow (pairToArrow.symm x)) =
          HalfSpaceGreenMultiplier.mulSecond P.tangential.cutoff
            data.tangentialChild.value data.tangentialChild.gradient
            data.tangentialChild.hessian 1 0 x
        rw [pairToArrow.apply_symm_apply, H.2.1 0,
          localizedJet_boundaryJet_normal_tangential])
    exact H.mono fun t ht ↦ ht (mem_univ _)
  have hbase : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ) :=
    RootData.reflectedTangentialChild_valueTrace_zero e c z data
  have htangent : Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
      Q hbase
  have hQchi : Qchi.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hbase, htangent] with t hv ht
    change P.tangential.cutoff (boundaryPoint t) * Q.firstTrace 1 t +
      fderiv ℝ P.tangential.cutoff (boundaryPoint t) (coordinateAxis 1) *
        valueTrace base t = 0
    rw [ht, hv]
    simp
  exact htrace.trans hQchi

/-- The four successors as one genuine level indexed by newest-first words
`[k,parent]`. -/
def RootData.DepthTwoPackage.level
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    VariableEllipticWeakJetLevel.Level volume (Basis.finTwoProd ℝ) 2 where
  state word := P.state e c z
    (DirectionWord.head (DirectionWord.tail word))
    (DirectionWord.head word)

/-- The depth-two reflected level is coupled to an actual finite weak
gradient jet of the original root on the common physical core. -/
def RootData.DepthTwoPackage.rootGradientLevelData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData 2
      (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' P.commonCore) := by
  let base := (RootData.initialGradientLevel e c z data).restrict
    (image_mono P.commonCore_parent)
  have htop : ∀ j directions (hlength : directions.length = 2),
      ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' P.commonCore →
        ((P.level e c z).state ⟨directions, hlength⟩).gradient j y =
          base.jetData.jet j directions y := by
    intro j directions hlength
    rcases directions with _ | ⟨k, tail⟩
    · simp at hlength
    · rcases tail with _ | ⟨parent, rest⟩
      · simp at hlength
      · have hrest : rest = [] := by
          apply List.eq_nil_of_length_eq_zero
          simpa using hlength
        subst rest
        fin_cases parent
        · let parentState := RootData.reflectedChildState e c z data 0
          have hmixed : parentState.hessian k j =ᵐ[volume]
              parentState.hessian j k :=
            (parentState.second k j).unique
              (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
                (Basis.finTwoProd ℝ) parentState.gradient parentState.hessian
                  parentState.first parentState.second k j)
              ((parentState.hessian_memLp k j).locallyIntegrable (by norm_num))
              ((parentState.hessian_memLp j k).locallyIntegrable (by norm_num))
          filter_upwards [hmixed] with y hy
          intro hyU
          obtain ⟨x, hx, rfl⟩ := hyU
          change (P.normal.state e c z k).gradient j
            (pairToArrow.symm x) = _
          rw [P.normal.state_gradient e c z k j hx.1]
          change parentState.hessian k j (pairToArrow.symm x) = _
          rw [hy]
          change (RootData.reflectedChildState e c z data 0).hessian j k
              (pairToArrow.symm x) =
            (RootData.initialGradientLevel e c z data).jetData.jet j
              [k, 0] (pairToArrow.symm x)
          rw [RootData.reflectedChildState_hessian e c z data 0 j k
            (P.commonCore_parent e c z hx)]
          exact (RootData.initialGradientLevel_jet_two e c z data 0 j k
            (P.commonCore_parent e c z hx)).symm
        · let parentState := RootData.reflectedChildState e c z data 1
          have hmixed : parentState.hessian k j =ᵐ[volume]
              parentState.hessian j k :=
            (parentState.second k j).unique
              (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
                (Basis.finTwoProd ℝ) parentState.gradient parentState.hessian
                  parentState.first parentState.second k j)
              ((parentState.hessian_memLp k j).locallyIntegrable (by norm_num))
              ((parentState.hessian_memLp j k).locallyIntegrable (by norm_num))
          filter_upwards [hmixed] with y hy
          intro hyU
          obtain ⟨x, hx, rfl⟩ := hyU
          change (P.tangential.state e c z k).gradient j
            (pairToArrow.symm x) = _
          rw [P.tangential.state_gradient e c z k j hx.2]
          change parentState.hessian k j (pairToArrow.symm x) = _
          rw [hy]
          change (RootData.reflectedChildState e c z data 1).hessian j k
              (pairToArrow.symm x) =
            (RootData.initialGradientLevel e c z data).jetData.jet j
              [k, 1] (pairToArrow.symm x)
          rw [RootData.reflectedChildState_hessian e c z data 1 j k
            (P.commonCore_parent e c z hx)]
          exact (RootData.initialGradientLevel_jet_two e c z data 1 j k
            (P.commonCore_parent e c z hx)).symm
  let nextJet := base.jetData.succAE (P.level e c z).state htop
  exact
    { level := P.level e c z
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.extend_next_top
          base.jetData (P.level e c z).state j q tail hlength }

/-- Extending the root jet to depth two preserves every previously selected
representative through word length two. -/
theorem RootData.DepthTwoPackage.rootGradientJet_eq_initial
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (j : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length ≤ 2) :
    (P.rootGradientLevelData e c z).jetData.jet j directions =
      (RootData.initialGradientLevel e c z data).jetData.jet j directions := by
  let base := (RootData.initialGradientLevel e c z data).restrict
    (image_mono P.commonCore_parent)
  change VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.extend
      base.jetData (P.level e c z).state j directions = _
  rw [VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.extend_of_length_le
    base.jetData (P.level e c z).state j directions hlength]
  rfl

/-- Generic retained equation for one reflected grandchild.  The only
package-specific input is its exact gradient reading on an arrow-coordinate
core contained in the parent equation domain. -/
theorem RootData.grandchildEquation_of_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (parent k : Fin 2)
    (child : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (U : Set CoordinatePlane) (hU : IsOpen U) (hUparent : U ⊆ data.core)
    (hgradient : ∀ x ∈ U, ∀ j,
      child.gradient j (pairToArrow.symm x) =
        (transportedState
          (RootData.reflectedChildState e c z data parent)).hessian k j x) :
    let a := pairCoefficient
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
    let seed := (RootData.reflectedChildLocalEquationFirstJet
      e c z data parent).restrict
        (show pairToArrow.symm '' U ⊆ pairToArrow.symm '' data.core from
          image_mono hUparent)
    ∀ φ : PairPlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ pairToArrow.symm '' U →
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux a child.gradient i x *
          fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) volume ∧
      Integrable (fun x ↦
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k) a
          (RootData.reflectedChildState e c z data parent).gradient
          (RootData.reflectedChildState e c z data parent).hessian
          (seed.sourceDerivative k) x * φ x) volume ∧
      (∫ x, ∑ i,
        VariableEllipticWeakDivergence.flux a child.gradient i x *
          fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) =
        ∫ x,
          VariableEllipticDifferentiatedWeakEquation.differentiatedSource
            (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k) a
            (RootData.reflectedChildState e c z data parent).gradient
            (RootData.reflectedChildState e c z data parent).hessian
            (seed.sourceDerivative k) x * φ x := by
  dsimp only
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let a := pairCoefficient A
  let parentState := RootData.reflectedChildState e c z data parent
  let seed := (RootData.reflectedChildLocalEquationFirstJet
    e c z data parent).restrict (image_mono hUparent)
  have hUpair : IsOpen (pairToArrow.symm '' U) :=
    pairToArrow.symm.isOpenMap U hU
  have ha (i j : Fin 2) : ContDiffOn ℝ 2 (a i j)
      (pairToArrow.symm '' U) := by
    change ContDiffOn ℝ 2 ((A i j) ∘ pairToArrow)
      (pairToArrow.symm '' U)
    apply ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).comp
          pairToArrow.contDiff.contDiffOn
    rintro y ⟨x, hx, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset
      (data.core_upper (hUparent hx))
  have hmixed (j : Fin 2) : parentState.hessian k j =ᵐ[volume]
      parentState.hessian j k :=
    (parentState.second k j).unique
      (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
        (Basis.finTwoProd ℝ) parentState.gradient parentState.hessian
          parentState.first parentState.second k j)
      ((parentState.hessian_memLp k j).locallyIntegrable (by norm_num))
      ((parentState.hessian_memLp j k).locallyIntegrable (by norm_num))
  have hchild : ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' U → ∀ j,
      child.gradient j y = parentState.hessian j k y := by
    filter_upwards [hmixed 0, hmixed 1] with y hy0 hy1
    intro hyU j
    obtain ⟨x, hx, rfl⟩ := hyU
    rw [hgradient x hx j]
    change parentState.hessian k j (pairToArrow.symm x) =
      parentState.hessian j k (pairToArrow.symm x)
    fin_cases j
    · exact hy0
    · exact hy1
  exact seed.differentiatedEquationOnChildAELocal hUpair ha k hchild

/-- Paper-facing predicate saying that a reflected grandchild carries the
correct once-more differentiated parent equation on a specified core. -/
def RootData.GrandchildEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (parent k : Fin 2)
    (child : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (U : Set CoordinatePlane) : Prop :=
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let source := VariableEllipticDifferentiatedWeakEquation.differentiatedSource
    (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k) a
    (RootData.reflectedChildState e c z data parent).gradient
    (RootData.reflectedChildState e c z data parent).hessian
    ((RootData.reflectedChildLocalEquationFirstJet
      e c z data parent).sourceDerivative k)
  ∀ φ : PairPlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ pairToArrow.symm '' U →
    Integrable (fun x ↦ ∑ i,
      VariableEllipticWeakDivergence.flux a child.gradient i x *
        fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) volume ∧
    Integrable (fun x ↦ source x * φ x) volume ∧
    (∫ x, ∑ i,
      VariableEllipticWeakDivergence.flux a child.gradient i x *
        fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) =
      ∫ x, source x * φ x

/-- The two successors of the normal parent retain their exact physical
differentiated equations. -/
theorem RootData.NormalGrandchildPackage.equation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.NormalGrandchildPackage) (k : Fin 2) :
    RootData.GrandchildEquation e c z data 0 k
      (P.state e c z k) P.core := by
  unfold RootData.GrandchildEquation
  simpa only [VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.restrict]
    using RootData.grandchildEquation_of_gradient e c z data 0 k
      (P.state e c z k) P.core P.core_open P.core_parent
      (fun x hx j ↦ P.state_gradient e c z k j hx)

/-- The two successors of the tangential parent retain their exact physical
differentiated equations. -/
theorem RootData.TangentialGrandchildPackage.equation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k : Fin 2) :
    RootData.GrandchildEquation e c z data 1 k
      (P.state e c z k) P.core := by
  unfold RootData.GrandchildEquation
  simpa only [VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.restrict]
    using RootData.grandchildEquation_of_gradient e c z data 1 k
      (P.state e c z k) P.core P.core_open P.core_parent
      (fun x hx j ↦ P.state_gradient e c z k j hx)

/-- Uniform selection of the retained equation for any of the four
grandchildren, restricted to the common physical core. -/
theorem RootData.DepthTwoPackage.equation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    RootData.GrandchildEquation e c z data parent k
      (P.state e c z parent k) P.commonCore := by
  fin_cases parent
  · intro φ hφ hφc hφU
    exact P.normal.equation e c z k φ hφ hφc
      (hφU.trans (image_mono inter_subset_left))
  · intro φ hφ hφc hφU
    exact P.tangential.equation e c z k φ hφ hφc
      (hφU.trans (image_mono inter_subset_right))

/-- Canonical second source layer obtained by differentiating the retained
first source expression in the absolute depth-two root jet. -/
def RootData.DepthTwoPackage.secondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) : PairPlane → ℝ :=
  let seed := (RootData.reflectedChildLocalEquationFirstJet
    e c z data parent).restrict (image_mono P.commonCore_parent)
  seed.secondDerivativeUsing (fun _ _ ↦ 0)
    (P.rootGradientLevelData e c z).jetData.jet k q

/-- The first source derivative in every parent equation has the canonical
weak derivative supplied by the actual depth-two root jet. -/
theorem RootData.DepthTwoPackage.sourceDerivative_weak_secondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((RootData.reflectedChildLocalEquationFirstJet
        e c z data parent).sourceDerivative k)
      (P.secondSource e c z parent k q) ((Basis.finTwoProd ℝ) q)
      (pairToArrow.symm '' P.commonCore) := by
  let U := pairToArrow.symm '' P.commonCore
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rawSeed := RootData.reflectedChildLocalEquationFirstJet
    e c z data parent
  let seed := rawSeed.restrict (image_mono P.commonCore_parent)
  let rootJet := (P.rootGradientLevelData e c z).jetData
  let loadJet : List (Fin 2) → PairPlane → ℝ := fun _ _ ↦ 0
  have hU : IsOpen U := pairToArrow.symm.isOpenMap _ P.commonCore_open
  have ha (i j : Fin 2) : ContDiffOn ℝ ∞ (a i j) U := by
    change ContDiffOn ℝ ∞
      ((RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff i j) ∘ pairToArrow) U
    apply (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).comp
          pairToArrow.contDiff.contDiffOn
    rintro y ⟨x, hx, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset
      (data.core_upper (P.commonCore_parent e c z hx))
  let expression := SmoothLinearExpr.directionalDerivative
    (VariableEllipticSourceExpression.SourceAtom.next k)
    ((Basis.finTwoProd ℝ) k)
    (VariableEllipticSourceExpression.equationSource
      (Basis.finTwoProd ℝ) a seed.directions)
  have horder : SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ match atom with
        | .load directions => directions.length ≤ seed.directions.length + 1
        | .gradient _ directions =>
            directions.length ≤ seed.directions.length + 1)
      expression := by
    dsimp only [expression]
    refine SmoothLinearExpr.AtomsSatisfy.directionalDerivative
      (VariableEllipticSourceExpression.atomsSatisfy_equationSource_order
        (Basis.finTwoProd ℝ) a seed.directions)
      (VariableEllipticSourceExpression.SourceAtom.next k)
      ((Basis.finTwoProd ℝ) k) ?_ ?_
    · intro atom hatom
      cases atom with
      | load directions => exact hatom.trans (Nat.le_succ _)
      | gradient j directions => exact hatom.trans (Nat.le_succ _)
    · intro atom hatom
      cases atom with
      | load directions =>
          simpa [VariableEllipticSourceExpression.SourceAtom.next] using
            Nat.succ_le_succ hatom
      | gradient j directions =>
          simpa [VariableEllipticSourceExpression.SourceAtom.next] using
            Nat.succ_le_succ hatom
  have hseedLength : seed.directions.length + 1 = 2 := by
    rfl
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (VariableEllipticSourceExpression.atomValue loadJet rootJet.jet)
      (VariableEllipticSourceExpression.SourceAtom.next q)
      ((Basis.finTwoProd ℝ) q) expression := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            ((Basis.finTwoProd ℝ) q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact rootJet.weak q j directions (by
            rw [hseedLength] at hatom
            exact hatom))
  have hfirst : Set.EqOn
      (SmoothLinearExpr.eval
        (VariableEllipticSourceExpression.atomValue loadJet rootJet.jet)
        expression) (seed.sourceDerivative k) U := by
    have heval : Set.EqOn
        (SmoothLinearExpr.eval
          (VariableEllipticSourceExpression.atomValue loadJet rootJet.jet)
          expression)
        (SmoothLinearExpr.eval
          (VariableEllipticSourceExpression.atomValue
            seed.loadJet seed.gradientJet) expression) U := by
      apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
      exact horder.mono (by
        intro atom hatom
        cases atom with
        | load directions =>
            intro x hx
            rfl
        | gradient j directions =>
            intro x hx
            have hlen : directions.length ≤ 2 := by
              rw [hseedLength] at hatom
              exact hatom
            change rootJet.jet j directions x = seed.gradientJet j directions x
            rw [P.rootGradientJet_eq_initial e c z j directions hlen]
            rfl)
    intro x hx
    rw [heval hx]
    exact (congrFun (seed.sourceDerivative_eq k) x).symm
  have H := seed.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms_on
    hU ha loadJet rootJet.jet k q hatoms hfirst
  have H' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (rawSeed.sourceDerivative k)
      (seed.secondDerivativeUsing loadJet rootJet.jet k q)
      ((Basis.finTwoProd ℝ) q) U := by
    apply H.congr_on
    · intro _ _
      rfl
    · intro _ _
      rfl
  simpa [RootData.DepthTwoPackage.secondSource, rawSeed, seed, rootJet,
    loadJet, U] using H'

/-- The same canonical second source layer in the physical arrow
coordinates. -/
def RootData.DepthTwoPackage.physicalSecondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    CoordinatePlane → ℝ :=
  P.secondSource e c z parent k q ∘ pairToArrow.symm

/-- Ordered physical fourth tensor selected by the genuine depth-two root
jet.  The newest derivative is stored first, so `[r,q,i]` is the
`r`-derivative of the ordered third slot `[q,i]`. -/
def RootData.DepthTwoPackage.physicalFourthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (j i q r : Fin 2) : CoordinatePlane → ℝ :=
  (P.rootGradientLevelData e c z).jetData.jet j [r, q, i] ∘
    pairToArrow.symm

/-- Every finite root-jet edge through depth two transports to the physical
common core with the expected coordinate direction. -/
theorem RootData.DepthTwoPackage.physicalRootGradientJet_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (j r : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((P.rootGradientLevelData e c z).jetData.jet j directions ∘
        pairToArrow.symm)
      ((P.rootGradientLevelData e c z).jetData.jet j (r :: directions) ∘
        pairToArrow.symm)
      (coordinateAxis r) P.commonCore := by
  have Hpair := (P.rootGradientLevelData e c z).jetData.weak
    r j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

/-- Every ordered fourth-root derivative supplied by the depth-two level is
globally `L²` on the physical closed half-plane. -/
theorem RootData.DepthTwoPackage.physicalFourthTensor_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (j i q r : Fin 2) :
    MemLp (P.physicalFourthTensor e c z j i q r) 2
      (volume.restrict upperHalfPlane) := by
  change MemLp
    ((P.rootGradientLevelData e c z).jetData.jet j [r, q, i] ∘
      pairToArrow.symm) 2 (volume.restrict upperHalfPlane)
  rw [(P.rootGradientLevelData e c z).top_hessian_eq
    j r [q, i] (by simp)]
  exact ((((P.rootGradientLevelData e c z).level.state
    ⟨[q, i], by simp⟩).hessian_memLp j r).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane

/-- The coefficient-derivative contribution to the full equation source of
the grandchild obtained from parent `parent` in direction `k`.  It is
evaluated on the actual transported parent state, rather than on the root
state. -/
def RootData.DepthTwoPackage.boundaryGrandchildCoefficientSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) : CoordinatePlane → ℝ :=
  let parentState := transportedState
    (RootData.reflectedChildState e c z data parent)
  HalfSpaceWithinDirectionalSource.source
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    parentState.gradient parentState.hessian k

/-- Boundary-valid derivative of the coefficient contribution to a
grandchild source.  The required ordered third jet of the parent is the
corresponding slice of the canonical depth-two root jet. -/
def RootData.DepthTwoPackage.boundaryGrandchildCoefficientSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) : CoordinatePlane → ℝ :=
  let parentState := transportedState
    (RootData.reflectedChildState e c z data parent)
  HalfSpaceWithinDirectionalSource.sourceDerivative
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    parentState.gradient parentState.hessian
    (fun j i r ↦ P.physicalFourthTensor e c z j parent i r) k q

/-- The coefficient contribution to every grandchild load is globally
`L²` on the physical closed half-plane. -/
theorem RootData.DepthTwoPackage.boundaryGrandchildCoefficientSource_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    MemLp (P.boundaryGrandchildCoefficientSource e c z parent k) 2
      (volume.restrict upperHalfPlane) := by
  exact HalfSpaceWithinDirectionalSource.memLp
    (RootData.reflectedChildInteriorApprox e c z data parent)
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart) k

/-- The boundary-valid derivative of the grandchild coefficient source is
also globally `L²` up to the seam. -/
theorem RootData.DepthTwoPackage.boundaryGrandchildCoefficientSourceDerivative_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    MemLp
      (P.boundaryGrandchildCoefficientSourceDerivative e c z parent k q) 2
      (volume.restrict upperHalfPlane) := by
  let parentState := transportedState
    (RootData.reflectedChildState e c z data parent)
  exact HalfSpaceWithinDirectionalSource.sourceDerivative_memLp
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    parentState.gradient parentState.hessian
    (fun j i r ↦ P.physicalFourthTensor e c z j parent i r)
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart)
    (fun j ↦ (parentState.gradient_memLp j).restrict upperHalfPlane)
    (fun j i ↦ (parentState.hessian_memLp j i).restrict upperHalfPlane)
    (fun j i r ↦ P.physicalFourthTensor_memLp e c z j parent i r) k q

/-- The coefficient contribution and its boundary-valid derivative form the
correct local weak graph on the common physical core. -/
theorem RootData.DepthTwoPackage.boundaryGrandchildCoefficientSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (P.boundaryGrandchildCoefficientSource e c z parent k)
      (P.boundaryGrandchildCoefficientSourceDerivative e c z parent k q)
      (coordinateAxis q) P.commonCore := by
  let parentState := transportedState
    (RootData.reflectedChildState e c z data parent)
  have hg (j r : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (parentState.gradient j) (parentState.hessian j r)
        (coordinateAxis r) P.commonCore := by
    refine ⟨(parentState.second j r).toOn, ?_⟩
    intro K _hK _hKU
    exact ⟨(parentState.gradient_memLp j).restrict K,
      (parentState.hessian_memLp j r).restrict K⟩
  have hh (j i r : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (parentState.hessian j i)
        (P.physicalFourthTensor e c z j parent i r)
        (coordinateAxis r) P.commonCore := by
    have H := P.physicalRootGradientJet_weak e c z j r [i, parent] (by simp)
    apply H.congr_on
    · intro x hx
      calc
        (P.rootGradientLevelData e c z).jetData.jet j [i, parent]
            (pairToArrow.symm x) =
            (RootData.initialGradientLevel e c z data).jetData.jet
              j [i, parent] (pairToArrow.symm x) :=
          congrFun (P.rootGradientJet_eq_initial e c z j [i, parent]
            (by simp)) (pairToArrow.symm x)
        _ = HalfSpaceBoundaryH3FiniteJet.thirdComponent
              data.thirdTangential data.thirdMixed data.thirdNormal
              parent j i x :=
          RootData.initialGradientLevel_jet_two e c z data parent j i
            (P.commonCore_parent e c z hx)
        _ = parentState.hessian j i x := by
          exact (RootData.reflectedChildState_hessian e c z data parent j i
            (P.commonCore_parent e c z hx)).symm
    · intro _ _
      rfl
  exact HalfSpaceWithinDirectionalSource.source_weak_sourceDerivative
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    parentState.gradient parentState.hessian
    (fun j i r ↦ P.physicalFourthTensor e c z j parent i r)
    P.commonCore_open (fun x hx ↦ P.normal.core_upper hx.1)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart) hg hh k q

/-- Closed-half-plane representative of the second derivative of the source
in the equation for the reflected child `parent`. -/
def RootData.DepthTwoPackage.boundarySecondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    CoordinatePlane → ℝ :=
  HalfSpaceWithinDirectionalSource.sourceSecondDerivative
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h
    (RootData.reflectedChildThirdTensor e c z data)
    (P.physicalFourthTensor e c z) parent k q

/-- The boundary-valid second source is genuinely `L²` up to the seam. -/
theorem RootData.DepthTwoPackage.boundarySecondSource_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    MemLp (P.boundarySecondSource e c z parent k q) 2
      (volume.restrict upperHalfPlane) := by
  exact HalfSpaceWithinDirectionalSource.sourceSecondDerivative_memLp
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h
    (RootData.reflectedChildThirdTensor e c z data)
    (P.physicalFourthTensor e c z)
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart)
    data.interiorApprox.first_memLp data.interiorApprox.second_memLp
    (RootData.reflectedChildThirdTensor_memLp e c z data)
    (P.physicalFourthTensor_memLp e c z) parent k q

/-- The boundary-valid second source is the weak derivative of the genuine
physical first source derivative on the common strict-upper core. -/
theorem RootData.DepthTwoPackage.physicalSourceDerivative_weak_boundarySecondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (RootData.reflectedChildSourceDerivative e c z data parent k)
      (P.boundarySecondSource e c z parent k q) (coordinateAxis q)
      P.commonCore := by
  have hg (j r : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (g j) (h j r) (coordinateAxis r) P.commonCore := by
    have H := P.physicalRootGradientJet_weak e c z j r [] (by simp)
    apply H.congr_on
    · intro x hx
      change (P.rootGradientLevelData e c z).jetData.jet j []
          (pairToArrow.symm x) = g j x
      rw [(P.rootGradientLevelData e c z).jetData.gradient_eq]
      exact data.state_gradient x (P.commonCore_parent e c z hx) j
    · intro x hx
      change (P.rootGradientLevelData e c z).jetData.jet j [r]
          (pairToArrow.symm x) = h j r x
      rw [P.rootGradientJet_eq_initial e c z j [r] (by simp)]
      rw [(RootData.initialGradientLevel e c z data).jetData.hessian_eq]
      exact data.state_hessian x (P.commonCore_parent e c z hx) j r
  have hh (j i r : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h j i) (RootData.reflectedChildThirdTensor e c z data j i r)
      (coordinateAxis r) P.commonCore := by
    have H := P.physicalRootGradientJet_weak e c z j r [i] (by simp)
    apply H.congr_on
    · intro x hx
      change (P.rootGradientLevelData e c z).jetData.jet j [i]
          (pairToArrow.symm x) = h j i x
      rw [P.rootGradientJet_eq_initial e c z j [i] (by simp)]
      rw [(RootData.initialGradientLevel e c z data).jetData.hessian_eq]
      exact data.state_hessian x (P.commonCore_parent e c z hx) j i
    · intro x _
      change (P.rootGradientLevelData e c z).jetData.jet j [r, i]
          (pairToArrow.symm x) =
        (RootData.initialGradientLevel e c z data).jetData.jet j [r, i]
          (pairToArrow.symm x)
      exact congrFun (P.rootGradientJet_eq_initial e c z j [r, i] (by simp))
        (pairToArrow.symm x)
  have ht (j i r s : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (RootData.reflectedChildThirdTensor e c z data j i r)
      (P.physicalFourthTensor e c z j i r s)
      (coordinateAxis s) P.commonCore := by
    have H := P.physicalRootGradientJet_weak e c z j s [r, i] (by simp)
    apply H.congr_on
    · intro x _
      change (P.rootGradientLevelData e c z).jetData.jet j [r, i]
          (pairToArrow.symm x) =
        (RootData.initialGradientLevel e c z data).jetData.jet j [r, i]
          (pairToArrow.symm x)
      exact congrFun (P.rootGradientJet_eq_initial e c z j [r, i] (by simp))
        (pairToArrow.symm x)
    · intro _ _
      rfl
  exact HalfSpaceWithinDirectionalSource.sourceDerivative_weak_sourceSecondDerivative
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h
    (RootData.reflectedChildThirdTensor e c z data)
    (P.physicalFourthTensor e c z) P.commonCore_open
    (fun x hx ↦ P.normal.core_upper hx.1)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart)
    hg hh ht parent k q

/-- Full boundary-valid right-hand side of a grandchild equation.  The first
summand differentiates the retained parent load; the second is the positive
physical representative of the coefficient term subtracted by
`differentiatedSource` under the project's divergence-source sign
convention. -/
def RootData.DepthTwoPackage.boundaryGrandchildSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) : CoordinatePlane → ℝ :=
  fun x ↦ RootData.reflectedChildSourceDerivative e c z data parent k x +
    P.boundaryGrandchildCoefficientSource e c z parent k x

/-- Boundary-valid weak derivative of the complete grandchild source. -/
def RootData.DepthTwoPackage.boundaryGrandchildSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) : CoordinatePlane → ℝ :=
  fun x ↦ P.boundarySecondSource e c z parent k q x +
    P.boundaryGrandchildCoefficientSourceDerivative e c z parent k q x

theorem RootData.DepthTwoPackage.boundaryGrandchildSource_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    MemLp (P.boundaryGrandchildSource e c z parent k) 2
      (volume.restrict upperHalfPlane) := by
  exact (RootData.reflectedChildSourceDerivative_memLp
    e c z data parent k).add
      (P.boundaryGrandchildCoefficientSource_memLp e c z parent k)

theorem RootData.DepthTwoPackage.boundaryGrandchildSourceDerivative_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    MemLp (P.boundaryGrandchildSourceDerivative e c z parent k q) 2
      (volume.restrict upperHalfPlane) := by
  exact (P.boundarySecondSource_memLp e c z parent k q).add
    (P.boundaryGrandchildCoefficientSourceDerivative_memLp
      e c z parent k q)

/-- The complete grandchild load has the complete boundary-valid weak
gradient required by the next seam-crossing energy cycle. -/
theorem RootData.DepthTwoPackage.boundaryGrandchildSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (P.boundaryGrandchildSource e c z parent k)
      (P.boundaryGrandchildSourceDerivative e c z parent k q)
      (coordinateAxis q) P.commonCore := by
  exact (P.physicalSourceDerivative_weak_boundarySecondSource
    e c z parent k q).add
      (P.boundaryGrandchildCoefficientSource_weak e c z parent k q)

/-- On the common physical core, the complete boundary-valid source is
exactly the right-hand side retained by the corresponding pair-coordinate
grandchild equation. -/
theorem RootData.DepthTwoPackage.boundaryGrandchildSource_eq_differentiatedSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.commonCore) :
    P.boundaryGrandchildSource e c z parent k x =
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k)
        (pairCoefficient
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff))
        (RootData.reflectedChildState e c z data parent).gradient
        (RootData.reflectedChildState e c z data parent).hessian
        ((RootData.reflectedChildLocalEquationFirstJet
          e c z data parent).sourceDerivative k) (pairToArrow.symm x) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parentPair := RootData.reflectedChildState e c z data parent
  let parentPhysical := transportedState parentPair
  let R := (RootData.reflectedChildLocalEquationFirstJet
    e c z data parent).sourceDerivative k
  have ha : ∀ i j, ContDiffOn ℝ 2 (A i j) P.commonCore := fun i j ↦
    ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun y hy ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper (P.commonCore_parent e c z hy)))
  have hzero :=
    HalfSpaceUpperGreenRetainedEquation.differentiatedSource_pairCoefficient_zero
      P.commonCore_open A ha parentPhysical.gradient parentPhysical.hessian
      k (pairToArrow.symm x) (by simpa using hx)
  have hzero' :
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k) (pairCoefficient A)
        parentPair.gradient parentPair.hessian 0 (pairToArrow.symm x) =
      LocalVariableEllipticDifferentiatedEquation.source k A
        parentPhysical.gradient parentPhysical.hessian x := by
    simpa [parentPhysical, parentPair, transportedState] using hzero
  have hR : R (pairToArrow.symm x) =
      RootData.reflectedChildSourceDerivative e c z data parent k x := by
    exact RootData.reflectedChildSourceDerivative_eq_on_core
      e c z data parent k (P.commonCore_parent e c z hx)
  have hcoefficient :
      P.boundaryGrandchildCoefficientSource e c z parent k x =
        LocalVariableEllipticDifferentiatedEquation.source k A
          parentPhysical.gradient parentPhysical.hessian x := by
    exact HalfSpaceWithinDirectionalSource.eq_local_source
      A parentPhysical.gradient parentPhysical.hessian k
        (P.normal.core_upper hx.1)
  change
    RootData.reflectedChildSourceDerivative e c z data parent k x +
        P.boundaryGrandchildCoefficientSource e c z parent k x =
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k) (pairCoefficient A)
        parentPair.gradient parentPair.hessian R (pairToArrow.symm x)
  rw [hcoefficient, ← hzero', ← hR]
  simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
    Pi.zero_apply]
  ring

/-- Every retained grandchild equation transported back to physical arrow
coordinates has `boundaryGrandchildSource` as its literal complete
right-hand side. -/
theorem RootData.DepthTwoPackage.grandchildEquation_arrow
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ P.commonCore →
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (P.state e c z parent k)).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦
        P.boundaryGrandchildSource e c z parent k x * φ x) volume ∧
      (∫ x, ∑ i,
        VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (P.state e c z parent k)).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, P.boundaryGrandchildSource e c z parent k x * φ x := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have H := LinearWeakPoissonTransport.equation volume volume pairToArrow
    (P.equation e c z parent k)
  intro φ hφ hφc hφU
  have himage : pairToArrow '' (pairToArrow.symm '' P.commonCore) =
      P.commonCore := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hx
      exact ⟨pairToArrow.symm x, ⟨x, hx, rfl⟩,
        pairToArrow.apply_symm_apply x⟩
  have hφU' : tsupport φ ⊆ pairToArrow ''
      (pairToArrow.symm '' P.commonCore) := by
    rwa [himage]
  have HT := H φ hφ hφc hφU'
  have hflux (x : CoordinatePlane) (i : Fin 2) :
      VariableEllipticWeakDivergence.flux (pairCoefficient A)
          (P.state e c z parent k).gradient i (pairToArrow.symm x) =
        VariableEllipticWeakDivergence.flux A
          (transportedState (P.state e c z parent k)).gradient i x := by
    simp only [VariableEllipticWeakDivergence.flux, pairCoefficient,
      transportedState, Function.comp_apply, pairToArrow.apply_symm_apply]
  have hsource :
      (fun x ↦
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          (Basis.finTwoProd ℝ) ((Basis.finTwoProd ℝ) k)
          (pairCoefficient A)
          (RootData.reflectedChildState e c z data parent).gradient
          (RootData.reflectedChildState e c z data parent).hessian
          ((RootData.reflectedChildLocalEquationFirstJet
            e c z data parent).sourceDerivative k) (pairToArrow.symm x) *
              φ x) =
        (fun x ↦ P.boundaryGrandchildSource e c z parent k x * φ x) := by
    funext x
    by_cases hx : x ∈ P.commonCore
    · rw [← P.boundaryGrandchildSource_eq_differentiatedSource
          e c z parent k hx]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hx (hφU hmem)
      have hzero : φ x = 0 := by
        by_contra hne
        exact hxt (subset_tsupport φ (Function.mem_support.mpr hne))
      simp [hzero]
  dsimp only [A] at hflux
  simp_rw [hflux] at HT
  rw [hsource] at HT
  simpa only [A, pairToArrow_finTwoProd] using HT

/-- Localize a complete grandchild source and convert its full-plane
interior equation into the zero-boundary half-plane identity consumed by
the boundary energy theorem. -/
theorem RootData.DepthTwoPackage.grandchildZeroBoundaryEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hUcore : U ∩ openUpperHalfPlane ⊆ P.commonCore)
    (hηone : ∀ x ∈ U ∩ openUpperHalfPlane,
      η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i,
        VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (P.state e c z parent k)).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, η x * P.boundaryGrandchildSource e c z parent k x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let child := transportedState (P.state e c z parent k)
  let R : CoordinatePlane → ℝ := fun x ↦
    η x * P.boundaryGrandchildSource e c z parent k x
  have hηtop : MemLp η (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hR : MemLp R 2 (volume.restrict upperHalfPlane) :=
    hηtop.fun_mul (P.boundaryGrandchildSource_memLp e c z parent k)
  have Hboundary :=
    HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation
      (toUpperGreenW22Data (P.grandchildInteriorApprox e c z parent k))
      A
      (fun i j ↦ (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j).of_le (by norm_num))
      (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z data.coefficientCutoff_compact)
      R hR hU (by
        intro φ hφ hφc hφsupport
        have H := P.grandchildEquation_arrow e c z parent k φ
          (hφ.of_le (by norm_num)) hφc (hφsupport.trans hUcore)
        have hsource :
            (fun x ↦ P.boundaryGrandchildSource e c z parent k x * φ x) =
              (fun x ↦ η x *
                P.boundaryGrandchildSource e c z parent k x * φ x) := by
          funext x
          by_cases hx : x ∈ tsupport φ
          · have hxU := hφsupport hx
            have hone := (hηone x hxU).self_of_nhds
            rw [hone]
            ring
          · have hzero : φ x = 0 := by
              by_contra hne
              exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
            simp [hzero]
        rw [hsource] at H
        simpa only [A, child, R, VariableEllipticWeakDivergence.flux,
          Finset.sum_mul] using H.2.2)
  intro φ hφ hφc hφzero hφsupport
  simpa only [A, child, R, VariableEllipticWeakDivergence.flux,
    Finset.sum_mul] using Hboundary φ hφ hφc hφzero hφsupport

/-- The physical first derivative of a reflected-child source has the
second weak derivative selected by the absolute depth-two jet. -/
theorem RootData.DepthTwoPackage.physicalSourceDerivative_weak_secondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (RootData.reflectedChildSourceDerivative e c z data parent k)
      (P.physicalSecondSource e c z parent k q) (coordinateAxis q)
      P.commonCore := by
  let seed := RootData.reflectedChildLocalEquationFirstJet
    e c z data parent
  have Hpair := P.sourceDerivative_weak_secondSource e c z parent k q
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  have Harrow' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (seed.sourceDerivative k ∘ pairToArrow.symm)
      (P.secondSource e c z parent k q ∘ pairToArrow.symm)
      (coordinateAxis q) P.commonCore := by
    simpa only [pairToArrow_finTwoProd,
      ContinuousLinearEquiv.image_symm_image] using Harrow
  apply Harrow'.congr_on
  · intro x hx
    exact RootData.reflectedChildSourceDerivative_eq_on_core
      e c z data parent k (P.commonCore_parent e c z hx)
  · intro _ _
    rfl

/-- The intrinsic closed-half-plane representative and the recursively
generated interior representative agree almost everywhere on the common
core.  This is a consequence of weak-derivative uniqueness, not a choice of
mixed Sobolev representatives. -/
theorem RootData.DepthTwoPackage.boundarySecondSource_ae_eq_physicalSecondSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k q : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ P.commonCore →
      P.boundarySecondSource e c z parent k q x =
        P.physicalSecondSource e c z parent k q x := by
  exact (P.physicalSourceDerivative_weak_boundarySecondSource
    e c z parent k q).unique_on P.commonCore_open
      (P.physicalSourceDerivative_weak_secondSource e c z parent k q)

/-- A cutoff crossing the physical seam produces the first-order smooth
approximation of a differentiated child source needed by the next boundary
energy cycle. -/
def RootData.DepthTwoPackage.boundaryLocalizedSourceDerivativeApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ P.commonCore) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x *
        RootData.reflectedChildSourceDerivative e c z data parent k x)
      (fun q x ↦ η x * P.boundarySecondSource e c z parent k q x +
        RootData.reflectedChildSourceDerivative e c z data parent k x *
          fderiv ℝ η x (coordinateAxis q)) := by
  let S := RootData.reflectedChildSourceDerivative e c z data parent k
  let DS := P.boundarySecondSource e c z parent k
  have hS : MemLp S 2 (volume.restrict upperHalfPlane) :=
    RootData.reflectedChildSourceDerivative_memLp e c z data parent k
  have hηtop : MemLp η (⊤ : ℝ≥0∞) (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hvalue : MemLp (fun x ↦ η x * S x) 2
      (volume.restrict upperHalfPlane) :=
    hηtop.fun_mul hS
  have hD (q : Fin 2) : MemLp (DS q) 2
      (volume.restrict upperHalfPlane) :=
    P.boundarySecondSource_memLp e c z parent k q
  have hηDtop (q : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ η x (coordinateAxis q)) (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hη
      (coordinateAxis q)).continuous.memLp_top_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hηc
          (coordinateAxis q)) volume).restrict upperHalfPlane
  have hfirst (q : Fin 2) : MemLp
      (fun x ↦ η x * DS q x +
        S x * fderiv ℝ η x (coordinateAxis q)) 2
      (volume.restrict upperHalfPlane) := by
    have hleft : MemLp (fun x ↦ η x * DS q x) 2
        (volume.restrict upperHalfPlane) := hηtop.fun_mul (hD q)
    have hright : MemLp
        (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) := by
      simpa only [mul_comm] using (hηDtop q).fun_mul hS
    exact hleft.add hright
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (P.physicalSourceDerivative_weak_boundarySecondSource e c z parent k)
    η hη hηc hηcore hvalue hfirst

/-- A seam-crossing cutoff approximation of the complete grandchild load,
including both the differentiated retained source and the coefficient term
evaluated on the parent state. -/
def RootData.DepthTwoPackage.boundaryLocalizedGrandchildSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ P.commonCore) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * P.boundaryGrandchildSource e c z parent k x)
      (fun q x ↦
        η x * P.boundaryGrandchildSourceDerivative e c z parent k q x +
        P.boundaryGrandchildSource e c z parent k x *
          fderiv ℝ η x (coordinateAxis q)) := by
  let S := P.boundaryGrandchildSource e c z parent k
  let DS := P.boundaryGrandchildSourceDerivative e c z parent k
  have hS : MemLp S 2 (volume.restrict upperHalfPlane) :=
    P.boundaryGrandchildSource_memLp e c z parent k
  have hηtop : MemLp η (⊤ : ℝ≥0∞) (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hvalue : MemLp (fun x ↦ η x * S x) 2
      (volume.restrict upperHalfPlane) :=
    hηtop.fun_mul hS
  have hD (q : Fin 2) : MemLp (DS q) 2
      (volume.restrict upperHalfPlane) :=
    P.boundaryGrandchildSourceDerivative_memLp e c z parent k q
  have hηDtop (q : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ η x (coordinateAxis q)) (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hη
      (coordinateAxis q)).continuous.memLp_top_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hηc
          (coordinateAxis q)) volume).restrict upperHalfPlane
  have hfirst (q : Fin 2) : MemLp
      (fun x ↦ η x * DS q x +
        S x * fderiv ℝ η x (coordinateAxis q)) 2
      (volume.restrict upperHalfPlane) := by
    have hleft : MemLp (fun x ↦ η x * DS q x) 2
        (volume.restrict upperHalfPlane) := hηtop.fun_mul (hD q)
    have hright : MemLp
        (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) := by
      simpa only [mul_comm] using (hηDtop q).fun_mul hS
    exact hleft.add hright
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (P.boundaryGrandchildSource_weak e c z parent k)
    η hη hηc hηcore hvalue hfirst

/-- The common seam carrier admits one energy cutoff shared by both parent
branches and all four grandchild equations. -/
theorem RootData.DepthTwoPackage.exists_commonBoundaryEnergyCutoff
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    ∃ (η : CoordinatePlane → ℝ) (U : Set CoordinatePlane) (D : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ P.commonCarrier ∧
      tsupport η ∩ openUpperHalfPlane ⊆ P.commonCore ∧
      IsOpen U ∧ T z ∈ U ∧ U ⊆ P.commonCarrier ∧
      U ∩ openUpperHalfPlane ⊆ P.commonCore ∧
      (∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1) ∧
      0 < D ∧ ∀ x,
        (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp P.commonCarrier_open
    (T z) P.center_mem_commonCarrier
  let K := Metric.closedBall (T z) (ε / 4)
  let V := Metric.ball (T z) (ε / 2)
  have hK : IsCompact K := isCompact_closedBall (x := T z) (r := ε / 4)
  have hV : IsOpen V := Metric.isOpen_ball
  have hKV : K ⊆ V :=
    Metric.closedBall_subset_ball (by linarith : ε / 4 < ε / 2)
  obtain ⟨η, D, hη, hηc, hηV, hηone, hηrange, hD, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hV hKV
  let U := Metric.ball (T z) (ε / 4)
  have hVcarrier : V ⊆ P.commonCarrier := by
    intro x hx
    apply hball
    exact Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hx
  have hUcarrier : U ⊆ P.commonCarrier := by
    intro x hx
    exact hVcarrier
      (Metric.ball_subset_ball (by linarith : ε / 4 ≤ ε / 2) hx)
  refine ⟨η, U, D, hη, hηc, hηV.trans hVcarrier, ?_,
    Metric.isOpen_ball, ?_, hUcarrier, ?_, ?_, hηrange, hD, hηderiv⟩
  · exact fun x hx ↦ P.commonCarrier_upper e c z
      ⟨hVcarrier (hηV hx.1), hx.2⟩
  · rw [Metric.mem_ball]
    simpa only [dist_self] using (show 0 < ε / 4 by positivity)
  · exact fun x hx ↦ P.commonCarrier_upper e c z
      ⟨hUcarrier hx.1, hx.2⟩
  · intro x hx
    exact hηone x (Metric.ball_subset_closedBall hx)

/-- One common seam cutoff together with first-order approximations of all
four complete grandchild loads required by the next boundary energy level. -/
structure RootData.DepthTwoSourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) where
  η : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  D : ℝ
  η_smooth : ContDiff ℝ ∞ η
  η_compact : HasCompactSupport η
  support_carrier : tsupport η ⊆ P.commonCarrier
  support_core : tsupport η ∩ openUpperHalfPlane ⊆ P.commonCore
  U_open : IsOpen U
  center_mem : T z ∈ U
  U_carrier : U ⊆ P.commonCarrier
  U_core : U ∩ openUpperHalfPlane ⊆ P.commonCore
  η_one : ∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  η_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1
  D_pos : 0 < D
  derivative_bound : ∀ x,
    (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D
  sourceApprox : ∀ parent k,
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * P.boundaryGrandchildSource e c z parent k x)
      (fun q x ↦
        η x * P.boundaryGrandchildSourceDerivative e c z parent k q x +
        P.boundaryGrandchildSource e c z parent k x *
          fderiv ℝ η x (coordinateAxis q))

theorem RootData.DepthTwoPackage.exists_sourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) : Nonempty (RootData.DepthTwoSourcePackage e c z P) := by
  obtain ⟨η, U, D, hη, hηc, hsupportCarrier, hsupportCore, hU,
    hcenter, hUcarrier, hUcore, hηone, hηrange, hD, hderiv⟩ :=
    P.exists_commonBoundaryEnergyCutoff e c z
  exact ⟨
    { η := η
      U := U
      D := D
      η_smooth := hη
      η_compact := hηc
      support_carrier := hsupportCarrier
      support_core := hsupportCore
      U_open := hU
      center_mem := hcenter
      U_carrier := hUcarrier
      U_core := hUcore
      η_one := hηone
      η_range := hηrange
      D_pos := hD
      derivative_bound := hderiv
      sourceApprox := fun parent k ↦
        P.boundaryLocalizedGrandchildSourceApprox e c z parent k
          η hη hηc hsupportCore }⟩

/-- Both independently proved parent packages exist simultaneously. -/
theorem RootData.exists_depthTwoPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    Nonempty data.DepthTwoPackage := by
  obtain ⟨P₀⟩ := RootData.exists_normalGrandchildPackage e c z data
  obtain ⟨P₁⟩ := RootData.exists_tangentialGrandchildPackage e c z data
  exact ⟨{ normal := P₀, tangential := P₁ }⟩

@[simp] theorem RootData.DepthTwoPackage.level_state_normal
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k : Fin 2) :
    (P.level e c z).state
        (DirectionWord.cons k (DirectionWord.cons 0 ⟨[], rfl⟩)) =
      P.normal.state e c z k := by
  rfl

@[simp] theorem RootData.DepthTwoPackage.level_state_tangential
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k : Fin 2) :
    (P.level e c z).state
        (DirectionWord.cons k (DirectionWord.cons 1 ⟨[], rfl⟩)) =
      P.tangential.state e c z k := by
  rfl

/-- On the normal-parent plateau, the depth-two value is the selected first
derivative of that parent. -/
theorem RootData.DepthTwoPackage.normal_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ P.normal.core) :
    ((P.level e c z).state
      (DirectionWord.cons k (DirectionWord.cons 0 ⟨[], rfl⟩))).value
        (pairToArrow.symm x) = data.normalChild.gradient k x := by
  rw [P.level_state_normal e c z k]
  exact P.normal.state_value e c z k hx

/-- The corresponding gradient is the normal parent's Hessian row. -/
theorem RootData.DepthTwoPackage.normal_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k j : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ P.normal.core) :
    ((P.level e c z).state
      (DirectionWord.cons k (DirectionWord.cons 0 ⟨[], rfl⟩))).gradient j
        (pairToArrow.symm x) = data.normalChild.hessian k j x := by
  rw [P.level_state_normal e c z k]
  exact P.normal.state_gradient e c z k j hx

/-- On the tangential-parent plateau, the depth-two value is the selected
first derivative of that parent. -/
theorem RootData.DepthTwoPackage.tangential_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ P.tangential.core) :
    ((P.level e c z).state
      (DirectionWord.cons k (DirectionWord.cons 1 ⟨[], rfl⟩))).value
        (pairToArrow.symm x) = data.tangentialChild.gradient k x := by
  rw [P.level_state_tangential e c z k]
  exact P.tangential.state_value e c z k hx

/-- The corresponding gradient is the tangential parent's Hessian row. -/
theorem RootData.DepthTwoPackage.tangential_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (k j : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ P.tangential.core) :
    ((P.level e c z).state
      (DirectionWord.cons k (DirectionWord.cons 1 ⟨[], rfl⟩))).gradient j
        (pairToArrow.symm x) = data.tangentialChild.hessian k j x := by
  rw [P.level_state_tangential e c z k]
  exact P.tangential.state_gradient e c z k j hx

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_depthTwoPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_depthTwoPackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.level

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.rootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.rootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.sourceDerivative_weak_secondSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.sourceDerivative_weak_secondSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalSourceDerivative_weak_secondSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalSourceDerivative_weak_secondSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalFourthTensor_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalFourthTensor_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundarySecondSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundarySecondSource_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalSourceDerivative_weak_boundarySecondSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalSourceDerivative_weak_boundarySecondSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundarySecondSource_ae_eq_physicalSecondSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundarySecondSource_ae_eq_physicalSecondSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryLocalizedSourceDerivativeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryLocalizedSourceDerivativeApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryGrandchildSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryGrandchildSource_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchildEquation_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchildEquation_arrow

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.tangentialTangentialGrandchild_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.tangentialTangentialGrandchild_valueTrace_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryLocalizedGrandchildSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.boundaryLocalizedGrandchildSourceApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_commonBoundaryEnergyCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_commonBoundaryEnergyCutoff

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_sourcePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_sourcePackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.NormalGrandchildPackage.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.NormalGrandchildPackage.equation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.equation

end AxiomCheck
