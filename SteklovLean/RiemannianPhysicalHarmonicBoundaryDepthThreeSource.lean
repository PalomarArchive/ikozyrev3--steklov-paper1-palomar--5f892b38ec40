module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthThreeEquation
public import SteklovLean.HalfSpaceWithinSourceExpressionLp
public import SteklovLean.VariableEllipticSourceExpressionTransport

@[expose] public section

/-!
# Recursive source jet at boundary depth three

The exact depth-three equation source is represented by the order-three
recursive source expression evaluated in the absolute root-gradient jet.
This module constructs its next weak derivative without expanding the
variable-coefficient Leibniz formula by hand.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression
open WeakSmoothLinearExpression
open HalfSpaceWithinSourceExpressionLp
open VariableEllipticSourceExpressionTransport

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

/-- The order-two recursive source, reevaluated in the depth-three absolute
jet so that its next derivative uses the same representatives as the new
level. -/
def RootData.DepthThreePackage.pairRecursiveGrandchildSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k : Fin 2) :
    PairPlane → ℝ :=
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  SmoothLinearExpr.eval
    (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource (Basis.finTwoProd ℝ) a [k, parent])

/-- Its canonical derivative in the direction that creates a depth-three
successor. -/
def RootData.DepthThreePackage.pairRecursiveGrandchildSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    PairPlane → ℝ :=
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  SmoothLinearExpr.eval
    (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative
      (SourceAtom.next next) ((Basis.finTwoProd ℝ) next)
      (equationSource (Basis.finTwoProd ℝ) a [k, parent]))

/-- Re-evaluating the old recursive source in the extended jet does not
change it: on the physical core it is the already verified complete
grandchild source. -/
theorem RootData.DepthThreePackage.pairRecursiveGrandchildSource_ae_eq_boundary
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' D.core →
      D.pairRecursiveGrandchildSource e c z parent k y =
        P.boundaryGrandchildSource e c z parent k (pairToArrow y) := by
  let w := Basis.finTwoProd ℝ
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let a := pairCoefficient A
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  let initialJet := (RootData.initialGradientLevel e c z data).jetData.jet
  let seed := RootData.reflectedChildLocalEquationFirstJet e c z data parent
  let parentState := RootData.reflectedChildState e c z data parent
  have hjet (j : Fin 2) (directions : List (Fin 2))
      (hlength : directions.length ≤ 2) :
      rootJet j directions = initialJet j directions :=
    (D.rootGradientJet_eq_depthTwo e c z j directions
      (hlength.trans (by norm_num))).trans
      (P.rootGradientJet_eq_initial e c z j directions hlength)
  have heval :
      SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
          (equationSource w a [k, parent]) =
        SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) initialJet)
          (equationSource w a [k, parent]) := by
    apply funext
    intro y
    apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
      ((atomsSatisfy_equationSource_order w a [k, parent]).mono (by
      intro atom hatom
      cases atom with
      | load directions => intro _ _; rfl
      | gradient j directions =>
          intro _ _
          exact congrFun (hjet j directions (by simpa using hatom)) _))
    exact Set.mem_univ y
  have hmixed (j : Fin 2) : ∀ᵐ y ∂volume,
      y ∈ pairToArrow.symm '' D.core →
      parentState.gradient j y = initialJet j [parent] y := by
    have H := RootData.reflectedChildState_gradient_ae_eq_parent_hessian
      e c z data parent j
    filter_upwards [H] with y hy
    intro hyU
    rw [hy (image_mono (D.core_parent.trans P.commonCore_parent) hyU)]
    exact congrFun
      ((RootData.initialGradientLevel e c z data).jetData.hessian_eq
        j parent).symm y
  filter_upwards [hmixed 0, hmixed 1] with y hy0 hy1
  intro hyU
  obtain ⟨x, hx, rfl⟩ := hyU
  have hxD : x ∈ D.core := by simpa using hx
  have hxP : x ∈ P.commonCore := D.core_parent hxD
  rw [pairToArrow.apply_symm_apply]
  rw [P.boundaryGrandchildSource_eq_differentiatedSource
    e c z parent k hxP]
  change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (equationSource w a [k, parent]) (pairToArrow.symm x) = _
  rw [congrFun heval (pairToArrow.symm x)]
  rw [congrFun (eval_equationSource_cons w a (fun _ _ ↦ 0)
    initialJet [parent] k) (pairToArrow.symm x)]
  have hH (j i : Fin 2) : initialJet j [i, parent] =
      parentState.hessian j i := by
    change (RootData.initialGradientLevel e c z data).jetData.jet
        j [i, parent] =
      (RootData.reflectedChildState e c z data parent).hessian j i
    rw [(RootData.initialGradientLevel e c z data).top_hessian_eq
      j i [parent] (by simp)]
    rfl
  have hR : SmoothLinearExpr.eval
      (atomValue (fun _ _ ↦ 0) initialJet)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k) (equationSource w a [parent])) =
      seed.sourceDerivative k := by
    exact (seed.sourceDerivative_eq k).symm
  have hyU : pairToArrow.symm x ∈ pairToArrow.symm '' D.core :=
    ⟨x, hxD, rfl⟩
  have hHfun : (fun j i ↦ initialJet j [i, parent]) =
      parentState.hessian := by
    funext j i
    exact hH j i
  rw [hHfun, hR]
  simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
    VariableEllipticWeakDivergence.source, Fin.sum_univ_two]
  rw [hy0 hyU, hy1 hyU]

/-- The reevaluated order-two source has the canonical derivative selected
by the extended absolute jet. -/
theorem RootData.DepthThreePackage.pairRecursiveGrandchildSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (D.pairRecursiveGrandchildSource e c z parent k)
      (D.pairRecursiveGrandchildSourceDerivative e c z parent k next)
      ((Basis.finTwoProd ℝ) next) (pairToArrow.symm '' D.core) := by
  let U := pairToArrow.symm '' D.core
  let w := Basis.finTwoProd ℝ
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData
  let loadJet : List (Fin 2) → PairPlane → ℝ := fun _ _ ↦ 0
  have hU : IsOpen U := pairToArrow.symm.isOpenMap _ D.core_open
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
      (data.core_upper (P.commonCore_parent e c z (D.core_parent hx)))
  have horder := atomsSatisfy_equationSource_order w a [k, parent]
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet rootJet.jet) (SourceAtom.next next) (w next)
      (equationSource w a [k, parent]) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            (w next)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact rootJet.weak next j directions
            ((by simpa using hatom : directions.length ≤ 2).trans
              (by norm_num)))
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    hU w a ha loadJet rootJet.jet [k, parent] next hatoms

/-- Weak-derivative uniqueness identifies the canonical recursive derivative
with the complete boundary-valid derivative of the old grandchild source. -/
theorem RootData.DepthThreePackage.pairRecursiveGrandchildSourceDerivative_ae_eq_boundary
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' D.core →
      D.pairRecursiveGrandchildSourceDerivative e c z parent k next y =
        P.boundaryGrandchildSourceDerivative e c z parent k next
          (pairToArrow y) := by
  let U := pairToArrow.symm '' D.core
  have hrec := (D.pairRecursiveGrandchildSource_weak e c z parent k next).congr_ae_on
    (D.pairRecursiveGrandchildSource_ae_eq_boundary e c z parent k)
    (.of_forall fun _ _ ↦ rfl)
  have hboundaryPhysical :=
    (P.boundaryGrandchildSource_weak e c z parent k next).restrict
      D.core_parent
  have hboundary := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow.symm hboundaryPhysical
  have hboundary' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (P.boundaryGrandchildSource e c z parent k ∘ pairToArrow)
      (P.boundaryGrandchildSourceDerivative e c z parent k next ∘ pairToArrow)
      ((Basis.finTwoProd ℝ) next) U := by
    simpa [U, pairToArrow_symm_coordinateAxis] using hboundary
  exact hrec.unique_on (pairToArrow.symm.isOpenMap _ D.core_open) hboundary'

/-- The order-three recursive equation source in pair coordinates, evaluated
in the actual absolute gradient jet through depth three. -/
def RootData.DepthThreePackage.pairRecursiveSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    PairPlane → ℝ :=
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  SmoothLinearExpr.eval
    (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource (Basis.finTwoProd ℝ) a [next, k, parent])

/-- Canonical next derivative of the order-three recursive equation source. -/
def RootData.DepthThreePackage.pairRecursiveSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) : PairPlane → ℝ :=
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  SmoothLinearExpr.eval
    (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative
      (SourceAtom.next q) ((Basis.finTwoProd ℝ) q)
      (equationSource (Basis.finTwoProd ℝ) a [next, k, parent]))

/-- The order-three recursive expression is the literal physical source of
the retained depth-three equation, almost everywhere on the common core. -/
theorem RootData.DepthThreePackage.pairRecursiveSource_ae_eq_depthThreeSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' D.core →
      D.pairRecursiveSource e c z parent k next y =
        P.depthThreeSource e c z parent k next (pairToArrow y) := by
  let w := Basis.finTwoProd ℝ
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let a := pairCoefficient A
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  let parentPair := P.state e c z parent k
  let firstParent := RootData.reflectedChildState e c z data parent
  let parentPhysical := transportedState parentPair
  have hG (j : Fin 2) : ∀ᵐ y ∂volume,
      y ∈ pairToArrow.symm '' D.core →
      rootJet j [k, parent] y = parentPair.gradient j y := by
    have hmixed : firstParent.hessian k j =ᵐ[volume]
        firstParent.hessian j k :=
      (firstParent.second k j).unique
        (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
          w firstParent.gradient firstParent.hessian
            firstParent.first firstParent.second k j)
        ((firstParent.hessian_memLp k j).locallyIntegrable (by norm_num))
        ((firstParent.hessian_memLp j k).locallyIntegrable (by norm_num))
    filter_upwards [hmixed] with y hy
    intro hyU
    obtain ⟨x, hx, rfl⟩ := hyU
    change (D.rootGradientLevelData e c z).jetData.jet
        j [k, parent] (pairToArrow.symm x) =
      (P.state e c z parent k).gradient j (pairToArrow.symm x)
    rw [D.rootGradientJet_eq_depthTwo e c z j [k, parent] (by simp)]
    rw [P.rootGradientJet_eq_initial e c z j [k, parent] (by simp)]
    rw [RootData.initialGradientLevel_jet_two e c z data parent j k
      (P.commonCore_parent e c z (D.core_parent hx))]
    rw [← RootData.reflectedChildState_hessian e c z data parent j k
      (P.commonCore_parent e c z (D.core_parent hx))]
    rw [← hy]
    fin_cases parent
    · exact (P.normal.state_gradient e c z k j (D.core_parent hx).1).symm
    · exact (P.tangential.state_gradient e c z k j
        (D.core_parent hx).2).symm
  have hH (j i : Fin 2) : rootJet j [i, k, parent] =
      parentPair.hessian j i := by
    change (D.rootGradientLevelData e c z).jetData.jet j [i, k, parent] =
      (P.state e c z parent k).hessian j i
    rw [D.rootGradientJet_eq_depthTwo e c z j [i, k, parent] (by simp)]
    rw [(P.rootGradientLevelData e c z).top_hessian_eq
      j i [k, parent] (by simp)]
    fin_cases parent <;> fin_cases k <;> rfl
  have hR :=
    D.pairRecursiveGrandchildSourceDerivative_ae_eq_boundary
      e c z parent k next
  filter_upwards [hG 0, hG 1, hR] with y hy0 hy1 hyR
  intro hyU
  have hxy : pairToArrow y ∈ D.core := by
    rcases hyU with ⟨x, hx, rfl⟩
    simpa using hx
  have ha (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) D.core := by
    exact ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper
          (P.commonCore_parent e c z (D.core_parent hx))))
  have hzero :=
    HalfSpaceUpperGreenRetainedEquation.differentiatedSource_pairCoefficient_zero
      D.core_open A ha parentPhysical.gradient parentPhysical.hessian
      next y hxy
  have hzero' :
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        w (w next) a parentPair.gradient parentPair.hessian 0 y =
      LocalVariableEllipticDifferentiatedEquation.source next A
        parentPhysical.gradient parentPhysical.hessian (pairToArrow y) := by
    simpa [parentPhysical, parentPair, transportedState] using hzero
  change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (equationSource w a [next, k, parent]) y = _
  rw [congrFun (eval_equationSource_cons w a (fun _ _ ↦ 0)
    rootJet [k, parent] next) y]
  have hHfun : (fun j i ↦ rootJet j [i, k, parent]) =
      parentPair.hessian := by
    funext j i
    exact hH j i
  rw [hHfun]
  have hGy (j : Fin 2) : rootJet j [k, parent] y =
      parentPair.gradient j y := by
    fin_cases j
    · exact hy0 hyU
    · exact hy1 hyU
  have hRy : D.pairRecursiveGrandchildSourceDerivative
      e c z parent k next y =
      P.boundaryGrandchildSourceDerivative e c z parent k next
        (pairToArrow y) := hyR hyU
  have hzeroRoot :
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        w (w next) a (fun j ↦ rootJet j [k, parent])
        parentPair.hessian 0 y =
      LocalVariableEllipticDifferentiatedEquation.source next A
        parentPhysical.gradient parentPhysical.hessian (pairToArrow y) := by
    simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
      VariableEllipticWeakDivergence.source, Fin.sum_univ_two,
      Pi.zero_apply] at hzero' ⊢
    rw [hGy 0, hGy 1]
    exact hzero'
  have hphysicalZero :
      VariableEllipticDifferentiatedWeakEquation.differentiatedSource
        coordinateAxis (coordinateAxis next) A parentPhysical.gradient
        parentPhysical.hessian 0 (pairToArrow y) =
      LocalVariableEllipticDifferentiatedEquation.source next A
        parentPhysical.gradient parentPhysical.hessian (pairToArrow y) := by
    have hc (i j : Fin 2) :
        VariableEllipticDifferentiatedWeakEquation.coefficientDirectionalDerivative
          (coordinateAxis next) A i j =
        LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          next A i j := rfl
    simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
      VariableEllipticWeakDivergence.source,
      LocalVariableEllipticDifferentiatedEquation.source,
      Pi.zero_apply, zero_sub, neg_neg, Fin.sum_univ_two]
    simp_rw [hc]
  change VariableEllipticDifferentiatedWeakEquation.differentiatedSource
      w (w next) a (fun j ↦ rootJet j [k, parent]) parentPair.hessian
      (D.pairRecursiveGrandchildSourceDerivative e c z parent k next) y =
    VariableEllipticDifferentiatedWeakEquation.differentiatedSource
      coordinateAxis (coordinateAxis next) A parentPhysical.gradient
      parentPhysical.hessian
      (P.boundaryGrandchildSourceDerivative e c z parent k next)
      (pairToArrow y)
  calc
    _ = D.pairRecursiveGrandchildSourceDerivative e c z parent k next y +
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          w (w next) a (fun j ↦ rootJet j [k, parent])
          parentPair.hessian 0 y := by
      simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
        Pi.zero_apply]
      ring
    _ = P.boundaryGrandchildSourceDerivative e c z parent k next
          (pairToArrow y) +
        LocalVariableEllipticDifferentiatedEquation.source next A
          parentPhysical.gradient parentPhysical.hessian (pairToArrow y) := by
      rw [hRy, hzeroRoot]
    _ = P.boundaryGrandchildSourceDerivative e c z parent k next
          (pairToArrow y) +
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis next) A parentPhysical.gradient
          parentPhysical.hessian 0 (pairToArrow y) := by rw [hphysicalZero]
    _ = _ := by
      simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
        Pi.zero_apply]
      ring


/-- The canonical order-three source has the next weak derivative supplied
by the genuine depth-three absolute root jet. -/
theorem RootData.DepthThreePackage.pairRecursiveSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (D.pairRecursiveSource e c z parent k next)
      (D.pairRecursiveSourceDerivative e c z parent k next q)
      ((Basis.finTwoProd ℝ) q) (pairToArrow.symm '' D.core) := by
  let U := pairToArrow.symm '' D.core
  let w := Basis.finTwoProd ℝ
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let rootJet := (D.rootGradientLevelData e c z).jetData
  let loadJet : List (Fin 2) → PairPlane → ℝ := fun _ _ ↦ 0
  have hU : IsOpen U := pairToArrow.symm.isOpenMap _ D.core_open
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
      (data.core_upper (P.commonCore_parent e c z (D.core_parent hx)))
  have horder := atomsSatisfy_equationSource_order w a [next, k, parent]
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet rootJet.jet) (SourceAtom.next q) (w q)
      (equationSource w a [next, k, parent]) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            (w q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact rootJet.weak q j directions (by simpa using hatom))
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    hU w a ha loadJet rootJet.jet [next, k, parent] q hatoms

/-- Every root-gradient representative actually used by the depth-three
source and its first derivative is globally `L²` in pair coordinates.  The
claim is special to the assembled geometric tower: the top slot at each
successive depth is the Hessian of a genuine global weak `H²` state. -/
theorem RootData.DepthThreePackage.pairRootGradientJet_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 4) :
    MemLp ((D.rootGradientLevelData e c z).jetData.jet j directions) 2
      volume := by
  rcases directions with _ | ⟨q, directions⟩
  · rw [(D.rootGradientLevelData e c z).jetData.gradient_eq]
    exact data.state.gradient_memLp j
  · rcases directions with _ | ⟨r, directions⟩
    · rw [(D.rootGradientLevelData e c z).jetData.hessian_eq]
      exact data.state.hessian_memLp j q
    · rcases directions with _ | ⟨s, directions⟩
      · rw [D.rootGradientJet_eq_depthTwo e c z j [q, r] (by simp)]
        rw [P.rootGradientJet_eq_initial e c z j [q, r] (by simp)]
        rw [(RootData.initialGradientLevel e c z data).top_hessian_eq
          j q [r] (by simp)]
        exact (((RootData.initialGradientLevel e c z data).level.state
          ⟨[r], by simp⟩).hessian_memLp j q)
      · rcases directions with _ | ⟨t, directions⟩
        · rw [D.rootGradientJet_eq_depthTwo e c z j [q, r, s] (by simp)]
          rw [(P.rootGradientLevelData e c z).top_hessian_eq
            j q [r, s] (by simp)]
          exact (((P.rootGradientLevelData e c z).level.state
            ⟨[r, s], by simp⟩).hessian_memLp j q)
        · rcases directions with _ | ⟨u, directions⟩
          · rw [(D.rootGradientLevelData e c z).top_hessian_eq
              j q [r, s, t] (by simp)]
            exact (((D.rootGradientLevelData e c z).level.state
              ⟨[r, s, t], by simp⟩).hessian_memLp j q)
          · simp only [List.length_cons] at hlength
            omega

/-- The same finite root jet has the required closed-half-plane `L²`
control after transport to the physical boundary coordinates. -/
theorem RootData.DepthThreePackage.physicalRootGradientJet_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 4) :
    MemLp
      ((D.rootGradientLevelData e c z).jetData.jet j directions ∘
        pairToArrow.symm) 2 (volume.restrict upperHalfPlane) := by
  exact ((D.pairRootGradientJet_memLp e c z j directions hlength).comp_measurePreserving
    (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane

/-- All atoms that can occur in the order-three recursive source or its
first formal derivative have genuine physical closed-half-plane `L²`
representatives.  The original load jet is identically zero. -/
theorem RootData.DepthThreePackage.physicalRootAtom_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (atom : SourceAtom)
    (horder : atom.order ≤ 4) :
    MemLp
      (atomValue (fun _ _ ↦ 0)
        (fun j directions ↦
          (D.rootGradientLevelData e c z).jetData.jet j directions ∘
            pairToArrow.symm) atom)
      2 (volume.restrict upperHalfPlane) := by
  cases atom with
  | load directions => exact MemLp.zero
  | gradient j directions =>
      exact D.physicalRootGradientJet_memLp e c z j directions horder

/-- Every edge of the depth-three absolute root jet transports to the
physical core with the corresponding coordinate direction. -/
theorem RootData.DepthThreePackage.physicalRootGradientJet_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 3) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((D.rootGradientLevelData e c z).jetData.jet j directions ∘
        pairToArrow.symm)
      ((D.rootGradientLevelData e c z).jetData.jet j (q :: directions) ∘
        pairToArrow.symm)
      (coordinateAxis q) D.core := by
  have Hpair := (D.rootGradientLevelData e c z).jetData.weak
    q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

/-- Physical-coordinate evaluation of the recursive order-three source in
the transported absolute root jet. -/
def RootData.DepthThreePackage.physicalSourceExpression
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource coordinateAxis A [next, k, parent])

/-- Its next physical formal derivative in a coordinate direction. -/
def RootData.DepthThreePackage.physicalSourceExpressionDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A [next, k, parent]))

/-- The physical recursive expression has the formal derivative selected by
the genuine depth-three absolute jet. -/
theorem RootData.DepthThreePackage.physicalSourceExpression_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (D.physicalSourceExpression e c z parent k next)
      (D.physicalSourceExpressionDerivative e c z parent k next q)
      (coordinateAxis q) D.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  let loadJet : List (Fin 2) → CoordinatePlane → ℝ := fun _ _ ↦ 0
  have ha (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) D.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper
          (P.commonCore_parent e c z (D.core_parent hx))))
  have horder := atomsSatisfy_equationSource_order coordinateAxis A
    [next, k, parent]
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume D.core
      (atomValue loadJet rootJet) (SourceAtom.next q) (coordinateAxis q)
      (equationSource coordinateAxis A [next, k, parent]) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            (coordinateAxis q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact D.physicalRootGradientJet_weak e c z j q directions
            (by simpa using hatom))
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    D.core_open coordinateAxis A ha loadJet rootJet [next, k, parent] q hatoms

/-- The complete physical order-three source expression is `L²` up to the
boundary. -/
theorem RootData.DepthThreePackage.physicalSourceExpression_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    MemLp (D.physicalSourceExpression e c z parent k next) 2
      (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · exact (atomsSatisfy_equationSource_order coordinateAxis A
      [next, k, parent]).mono (by
        intro atom horder
        apply D.physicalRootAtom_memLp e c z atom
        cases atom with
        | load directions =>
            simp only [SourceAtom.order, List.length_cons, List.length_nil] at horder ⊢
            omega
        | gradient j directions =>
            simp only [SourceAtom.order, List.length_cons, List.length_nil] at horder ⊢
            omega)
  · exact coefficientsMemLpTop_equationSource A
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z data.coefficientCutoff_compact i j)
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j)
      [next, k, parent]

/-- Both first derivatives of the complete physical order-three source
expression are `L²` on the closed upper half-plane. -/
theorem RootData.DepthThreePackage.physicalSourceExpressionDerivative_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    MemLp (D.physicalSourceExpressionDerivative e c z parent k next q) 2
      (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · have horder := atomsSatisfy_equationSource_order coordinateAxis A
      [next, k, parent]
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ 4)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
          (coordinateAxis q) (equationSource coordinateAxis A
            [next, k, parent])) :=
      horder.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q)
      (by
        intro atom h
        cases atom with
        | load directions =>
            simp only [SourceAtom.order, List.length_cons, List.length_nil] at h ⊢
            omega
        | gradient j directions =>
            simp only [SourceAtom.order, List.length_cons, List.length_nil] at h ⊢
            omega)
      (by
        intro atom h
        cases atom with
        | load directions =>
            simp only [SourceAtom.next, SourceAtom.order, List.length_cons,
              List.length_nil] at h ⊢
            omega
        | gradient j directions =>
            simp only [SourceAtom.next, SourceAtom.order, List.length_cons,
              List.length_nil] at h ⊢
            omega)
    exact hderivative.mono (by
      intro atom h
      exact D.physicalRootAtom_memLp e c z atom h)
  · exact coefficientsMemLpTop_directionalDerivative_equationSource A
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z data.coefficientCutoff_compact i j)
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j)
      [next, k, parent] q

/-- Physical-coordinate form of the recursive source. -/
def RootData.DepthThreePackage.physicalRecursiveSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    CoordinatePlane → ℝ :=
  D.pairRecursiveSource e c z parent k next ∘ pairToArrow.symm

/-- Physical-coordinate form of the next recursive source derivative. -/
def RootData.DepthThreePackage.physicalRecursiveSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) : CoordinatePlane → ℝ :=
  D.pairRecursiveSourceDerivative e c z parent k next q ∘ pairToArrow.symm

/-- The direct physical evaluation and the transported pair evaluation are
the same recursive source on the smooth physical core.  The statement uses
the arbitrary-order expression transport theorem, rather than a depth-three
coordinate expansion. -/
theorem RootData.DepthThreePackage.physicalSourceExpression_eq_recursive_on
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next : Fin 2) {x : CoordinatePlane} (hx : x ∈ D.core) :
    D.physicalSourceExpression e c z parent k next x =
      D.physicalRecursiveSource e c z parent k next x := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := (D.rootGradientLevelData e c z).jetData.jet
  let physicalRootJet := fun j directions ↦
    rootJet j directions ∘ pairToArrow.symm
  have hA (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) D.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun y hy ↦
      HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper
          (P.commonCore_parent e c z (D.core_parent hy))))
  have hcoeff (i j : Fin 2) : CoeffRelated pairToArrow D.core
      (Basis.finTwoProd ℝ) coordinateAxis
      (pairCoefficient A i j) (A i j) := by
    change CoeffRelated pairToArrow D.core
      (Basis.finTwoProd ℝ) coordinateAxis ((A i j) ∘ pairToArrow) (A i j)
    exact coeffRelated_comp pairToArrow D.core_open
      (Basis.finTwoProd ℝ) coordinateAxis pairToArrow_finTwoProd (hA i j)
  have hrelated := equationSource_related pairToArrow D.core
    (Basis.finTwoProd ℝ) coordinateAxis (pairCoefficient A) A hcoeff
    [next, k, parent]
  have hatom (atom : SourceAtom) (y : PairPlane) :
      atomValue (fun _ _ ↦ 0) rootJet atom y =
        atomValue (fun _ _ ↦ 0) physicalRootJet atom (pairToArrow y) := by
    cases atom <;> simp [atomValue, physicalRootJet, rootJet]
  have heval := hrelated.eval_eq
    (atomValue (fun _ _ ↦ 0) rootJet)
    (atomValue (fun _ _ ↦ 0) physicalRootJet) hatom
    (x := pairToArrow.symm x) (by simpa using hx)
  simpa [RootData.DepthThreePackage.physicalSourceExpression,
    RootData.DepthThreePackage.physicalRecursiveSource,
    RootData.DepthThreePackage.pairRecursiveSource, A, rootJet,
    physicalRootJet] using heval.symm

/-- The recursive weak source graph transports to the physical boundary
coordinates used by the retained depth-three equation. -/
theorem RootData.DepthThreePackage.physicalRecursiveSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (D.physicalRecursiveSource e c z parent k next)
      (D.physicalRecursiveSourceDerivative e c z parent k next q)
      (coordinateAxis q) D.core := by
  have Hpair := D.pairRecursiveSource_weak e c z parent k next q
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [RootData.DepthThreePackage.physicalRecursiveSource,
    RootData.DepthThreePackage.physicalRecursiveSourceDerivative,
    pairToArrow_finTwoProd, ContinuousLinearEquiv.image_symm_image] using Harrow

/-- The physical transport of the recursive expression agrees almost
everywhere with the literal source stored by the retained equation. -/
theorem RootData.DepthThreePackage.physicalRecursiveSource_ae_eq_depthThreeSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      D.physicalRecursiveSource e c z parent k next x =
        P.depthThreeSource e c z parent k next x := by
  have Hpair := D.pairRecursiveSource_ae_eq_depthThreeSource
    e c z parent k next
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume := by
    exact volume_preserving_finTwoArrow ℝ
  have Hpull := hp.quasiMeasurePreserving.ae Hpair
  filter_upwards [Hpull] with x hx
  intro hxD
  have hxU : pairToArrow.symm x ∈ pairToArrow.symm '' D.core :=
    ⟨x, hxD, rfl⟩
  simpa [RootData.DepthThreePackage.physicalRecursiveSource] using hx hxU

/-- The closed-half-plane physical expression represents the literal retained
source almost everywhere on the equation core. -/
theorem RootData.DepthThreePackage.physicalSourceExpression_ae_eq_depthThreeSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      D.physicalSourceExpression e c z parent k next x =
        P.depthThreeSource e c z parent k next x := by
  filter_upwards
    [D.physicalRecursiveSource_ae_eq_depthThreeSource e c z parent k next]
    with x hx
  intro hxD
  exact (D.physicalSourceExpression_eq_recursive_on
    e c z parent k next hxD).trans (hx hxD)

/-- The literal retained source may use the globally `L²` direct physical
formal derivative as its weak derivative representative on the core. -/
theorem RootData.DepthThreePackage.depthThreeSource_weak_physicalExpression
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (P.depthThreeSource e c z parent k next)
      (D.physicalSourceExpressionDerivative e c z parent k next q)
      (coordinateAxis q) D.core :=
  (D.physicalSourceExpression_weak e c z parent k next q).congr_ae_on
    (D.physicalSourceExpression_ae_eq_depthThreeSource
      e c z parent k next)
    (.of_forall fun _ _ ↦ rfl)

/-- The literal source in every retained depth-three equation has the full
next weak derivative selected by the absolute depth-three root jet. -/
theorem RootData.DepthThreePackage.depthThreeSource_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (P.depthThreeSource e c z parent k next)
      (D.physicalRecursiveSourceDerivative e c z parent k next q)
      (coordinateAxis q) D.core :=
  (D.physicalRecursiveSource_weak e c z parent k next q).congr_ae_on
    (D.physicalRecursiveSource_ae_eq_depthThreeSource e c z parent k next)
    (.of_forall fun _ _ ↦ rfl)

/-- The two constructed derivative representatives coincide on the core by
weak-derivative uniqueness. -/
theorem RootData.DepthThreePackage.physicalSourceExpressionDerivative_ae_eq_recursive
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next q : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      D.physicalSourceExpressionDerivative e c z parent k next q x =
        D.physicalRecursiveSourceDerivative e c z parent k next q x :=
  (D.depthThreeSource_weak_physicalExpression e c z parent k next q).unique_on
    D.core_open (D.depthThreeSource_weak e c z parent k next q)

/-- A cutoff crossing the physical seam produces the first-order smooth
approximation of the complete depth-three source required by the next
boundary energy cycle. -/
def RootData.DepthThreePackage.boundaryLocalizedDepthThreeSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ D.core) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * P.depthThreeSource e c z parent k next x)
      (fun q x ↦
        η x * D.physicalSourceExpressionDerivative e c z parent k next q x +
        P.depthThreeSource e c z parent k next x *
          fderiv ℝ η x (coordinateAxis q)) := by
  let S := P.depthThreeSource e c z parent k next
  let F := D.physicalSourceExpression e c z parent k next
  let DF := D.physicalSourceExpressionDerivative e c z parent k next
  have hF : MemLp F 2 (volume.restrict upperHalfPlane) :=
    D.physicalSourceExpression_memLp e c z parent k next
  have hDF (q : Fin 2) : MemLp (DF q) 2
      (volume.restrict upperHalfPlane) :=
    D.physicalSourceExpressionDerivative_memLp e c z parent k next q
  have hηtop : MemLp η (⊤ : ℝ≥0∞) (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hηDtop (q : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ η x (coordinateAxis q)) (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hη
      (coordinateAxis q)).continuous.memLp_top_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hηc
          (coordinateAxis q)) volume).restrict upperHalfPlane
  have hsource :=
    D.physicalSourceExpression_ae_eq_depthThreeSource e c z parent k next
  have hvalueEq : (fun x ↦ η x * S x) =ᵐ[volume.restrict upperHalfPlane]
      (fun x ↦ η x * F x) := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    filter_upwards [ae_restrict_of_ae hsource,
      ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx hxupper
    by_cases hzero : η x = 0
    · simp [hzero]
    · have hxt : x ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hzero)
      have hs : F x = S x := hx (hηcore ⟨hxt, hxupper⟩)
      rw [hs]
  have hvalueF : MemLp (fun x ↦ η x * F x) 2
      (volume.restrict upperHalfPlane) := hηtop.fun_mul hF
  have hvalue : MemLp (fun x ↦ η x * S x) 2
      (volume.restrict upperHalfPlane) :=
    (memLp_congr_ae hvalueEq).mpr hvalueF
  have hsourceDerivativeProductEq (q : Fin 2) :
      (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q))
        =ᵐ[volume.restrict upperHalfPlane]
      (fun x ↦ F x * fderiv ℝ η x (coordinateAxis q)) := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    filter_upwards [ae_restrict_of_ae hsource,
      ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx hxupper
    by_cases hzero : fderiv ℝ η x (coordinateAxis q) = 0
    · simp [hzero]
    · have hxd : x ∈ tsupport
          (fun y ↦ fderiv ℝ η y (coordinateAxis q)) :=
        subset_tsupport _ (Function.mem_support.mpr hzero)
      have hxt : x ∈ tsupport η :=
        EuclideanClosable.tsupport_fderiv_apply_subset
          (φ := η) (coordinateAxis q) hxd
      have hs : F x = S x := hx (hηcore ⟨hxt, hxupper⟩)
      rw [hs]
  have hfirst (q : Fin 2) : MemLp
      (fun x ↦ η x * DF q x +
        S x * fderiv ℝ η x (coordinateAxis q)) 2
      (volume.restrict upperHalfPlane) := by
    have hleft : MemLp (fun x ↦ η x * DF q x) 2
        (volume.restrict upperHalfPlane) := hηtop.fun_mul (hDF q)
    have hrightF : MemLp
        (fun x ↦ F x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) := by
      simpa only [mul_comm] using (hηDtop q).fun_mul hF
    have hright : MemLp
        (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) :=
      (memLp_congr_ae (hsourceDerivativeProductEq q)).mpr hrightF
    exact hleft.add hright
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (D.depthThreeSource_weak_physicalExpression e c z parent k next)
    η hη hηc hηcore hvalue hfirst

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveSource_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRecursiveSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRecursiveSource_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRootGradientJet_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRootGradientJet_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRootGradientJet_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRootGradientJet_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRootAtom_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalRootAtom_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpressionDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpressionDerivative_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_eq_recursive_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.physicalSourceExpression_eq_recursive_on

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.depthThreeSource_weak_physicalExpression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.depthThreeSource_weak_physicalExpression

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.boundaryLocalizedDepthThreeSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.boundaryLocalizedDepthThreeSourceApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveGrandchildSource_ae_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveGrandchildSource_ae_eq_boundary

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveGrandchildSourceDerivative_ae_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveGrandchildSourceDerivative_ae_eq_boundary

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveSource_ae_eq_depthThreeSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.pairRecursiveSource_ae_eq_depthThreeSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.depthThreeSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.depthThreeSource_weak

end AxiomCheck
