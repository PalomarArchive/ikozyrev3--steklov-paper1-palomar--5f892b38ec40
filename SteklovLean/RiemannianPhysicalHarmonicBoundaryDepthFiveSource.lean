module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetRootLevel

@[expose] public section

/-!
# Recursive source semantics at boundary depth five

The arbitrary reflection package supplies the fifth physical derivative
level and its equations.  This file evaluates the complete order-five
recursive source in the absolute root jet, proves its first weak derivative,
and identifies it almost everywhere with the literal source retained by the
successor equation.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open VariableEllipticWeakJetState
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation
open VariableEllipticSourceExpression
open WeakSmoothLinearExpression
open VariableEllipticSourceExpressionTransport
open VariableEllipticWeakJetLevel VariableEllipticWeakJetLevelAssembly
open HalfSpaceWithinSourceExpressionLp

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

/-- Every absolute representative needed by the order-five source and its
first derivative is globally `L²` in pair coordinates. -/
theorem RootData.DepthFourPackage.depthFivePairRootGradientJet_memLp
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
    (directions : List (Fin 2)) (hlength : directions.length ≤ 6) :
    MemLp
      ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j directions) 2 volume := by
  by_cases hold : directions.length ≤ 5
  · rw [F.depthFiveRootGradientJet_eq_depthFour
      e c z package hcore j directions hold]
    exact F.pairRootGradientJet_memLp e c z j directions hold
  · have htop : directions.length = 6 := by omega
    rcases directions with _ | ⟨q, tail⟩
    · simp at htop
    · have htail : tail.length = 5 := by
        simp only [List.length_cons] at htop
        omega
      rw [(F.depthFiveRootGradientLevelData e c z package hcore).top_hessian_eq
        j q tail htail]
      exact (((F.depthFiveRootGradientLevelData e c z package hcore).level.state
        ⟨tail, htail⟩).hessian_memLp j q)

/-- Closed-upper-half-plane `L²` control after transport to physical
coordinates. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_memLp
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
    (directions : List (Fin 2)) (hlength : directions.length ≤ 6) :
    MemLp
      ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
          j directions ∘ pairToArrow.symm)
      2 (volume.restrict upperHalfPlane) := by
  exact ((F.depthFivePairRootGradientJet_memLp e c z package hcore
    j directions hlength).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane

/-- Every atom occurring in the order-five source or its first formal
derivative has a physical closed-half-plane `L²` representative. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootAtom_memLp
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
    (hcore : package.core ⊆ F.core) (atom : SourceAtom)
    (horder : atom.order ≤ 6) :
    MemLp
      (atomValue (fun _ _ ↦ 0)
        (fun j directions ↦
          (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
              j directions ∘ pairToArrow.symm) atom)
      2 (volume.restrict upperHalfPlane) := by
  cases atom with
  | load directions => exact MemLp.zero
  | gradient j directions =>
      exact F.depthFivePhysicalRootGradientJet_memLp
        e c z package hcore j directions horder

/-- Physical-coordinate evaluation of the recursive order-five source. -/
def RootData.DepthFourPackage.depthFivePhysicalSourceExpression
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource coordinateAxis A [newest, last, next, k, parent])

/-- The next formal derivative of the order-five recursive source. -/
def RootData.DepthFourPackage.depthFivePhysicalSourceExpressionDerivative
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest q : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A
        [newest, last, next, k, parent]))

/-- The complete order-five recursive expression is `L²` up to the physical
boundary. -/
theorem RootData.DepthFourPackage.depthFivePhysicalSourceExpression_memLp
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest : Fin 2) :
    MemLp (F.depthFivePhysicalSourceExpression e c z package hcore
      parent k next last newest) 2 (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · exact (atomsSatisfy_equationSource_order coordinateAxis A
      [newest, last, next, k, parent]).mono (by
        intro atom horder
        apply F.depthFivePhysicalRootAtom_memLp e c z package hcore atom
        cases atom with
        | load directions =>
            simp only [SourceAtom.order, List.length_cons,
              List.length_nil] at horder ⊢
            omega
        | gradient j directions =>
            simp only [SourceAtom.order, List.length_cons,
              List.length_nil] at horder ⊢
            omega)
  · exact coefficientsMemLpTop_equationSource A
      (fun i j ↦
        RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
          e c z data.coefficientCutoff_compact i j)
      (fun i j ↦
        RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
          e c z data.center_boundary data.coefficientCutoff_smooth
            data.coefficientSupport_chart i j)
      [newest, last, next, k, parent]

/-- Both first formal derivatives of the complete order-five expression are
`L²` on the closed upper half-plane. -/
theorem RootData.DepthFourPackage.depthFivePhysicalSourceExpressionDerivative_memLp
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest q : Fin 2) :
    MemLp (F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
      parent k next last newest q) 2
      (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · have horder := atomsSatisfy_equationSource_order coordinateAxis A
      [newest, last, next, k, parent]
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ 6)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
          (coordinateAxis q) (equationSource coordinateAxis A
            [newest, last, next, k, parent])) :=
      horder.directionalDerivative (SourceAtom.next q)
        (coordinateAxis q)
        (by
          intro atom h
          cases atom <;>
            simp only [SourceAtom.order, List.length_cons,
              List.length_nil] at h ⊢ <;> omega)
        (by
          intro atom h
          cases atom <;>
            simp only [SourceAtom.next, SourceAtom.order, List.length_cons,
              List.length_nil] at h ⊢ <;> omega)
    exact hderivative.mono (by
      intro atom h
      exact F.depthFivePhysicalRootAtom_memLp
        e c z package hcore atom h)
  · exact coefficientsMemLpTop_directionalDerivative_equationSource A
      (fun i j ↦
        RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
          e c z data.coefficientCutoff_compact i j)
      (fun i j ↦
        RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
          e c z data.center_boundary data.coefficientCutoff_smooth
            data.coefficientSupport_chart i j)
      [newest, last, next, k, parent] q

/-- The recursive order-five expression has the formal weak derivative
selected by the genuine depth-five absolute jet. -/
theorem RootData.DepthFourPackage.depthFivePhysicalSourceExpression_weak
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F.depthFivePhysicalSourceExpression e c z package hcore
        parent k next last newest)
      (F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
        parent k next last newest q)
      (coordinateAxis q) package.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  let loadJet : List (Fin 2) → CoordinatePlane → ℝ := fun _ _ ↦ 0
  have ha (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) package.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper
          (P.commonCore_parent e c z
            (D.core_parent (F.core_parent (hcore hx))))))
  have horder := atomsSatisfy_equationSource_order coordinateAxis A
    [newest, last, next, k, parent]
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume package.core
      (atomValue loadJet rootJet) (SourceAtom.next q) (coordinateAxis q)
      (equationSource coordinateAxis A
        [newest, last, next, k, parent]) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            (coordinateAxis q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact F.depthFivePhysicalRootGradientJet_weak e c z package hcore
            j q directions (by simpa using hatom))
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    package.core_open coordinateAxis A ha loadJet rootJet
      [newest, last, next, k, parent] q hatoms

/-- The literal source in the retained depth-five successor equation. -/
def RootData.DepthFourPackage.depthFiveSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last newest : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parentState := transportedState (F.state e c z parent k next last)
  differentiatedSource coordinateAxis (coordinateAxis newest) A
    parentState.gradient parentState.hessian
    (F.physicalSourceExpressionDerivative e c z parent k next last newest)

/-- The recursive order-five expression agrees almost everywhere on the
common core with the literal source of the retained successor equation. -/
theorem RootData.DepthFourPackage.depthFivePhysicalSourceExpression_ae_eq_source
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      F.depthFivePhysicalSourceExpression e c z package hcore
          parent k next last newest x =
        F.depthFiveSource e c z parent k next last newest x := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  let oldRootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  let parentState := transportedState (F.state e c z parent k next last)
  have hG (j : Fin 2) : ∀ᵐ x ∂volume, x ∈ package.core →
      rootJet j [last, next, k, parent] x = parentState.gradient j x := by
    filter_upwards [F.physicalRootGradientJet_top_ae
      e c z parent k next last j] with x hx
    intro hxCore
    exact (hx (hcore hxCore)).symm
  have hH (j i : Fin 2) : rootJet j [i, last, next, k, parent] =
      parentState.hessian j i := by
    change ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j [i, last, next, k, parent]) ∘ pairToArrow.symm = _
    rw [F.depthFiveRootGradientJet_eq_depthFour e c z package hcore
      j [i, last, next, k, parent] (by simp)]
    rw [(F.rootGradientLevelData e c z).top_hessian_eq
      j i [last, next, k, parent] (by simp)]
    fin_cases parent <;> fin_cases k <;> fin_cases next <;>
      fin_cases last <;> rfl
  have hR : SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (SmoothLinearExpr.directionalDerivative (SourceAtom.next newest)
        (coordinateAxis newest)
        (equationSource coordinateAxis A [last, next, k, parent])) =
      F.physicalSourceExpressionDerivative e c z
        parent k next last newest := by
    apply funext
    intro x
    change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next newest)
          (coordinateAxis newest)
          (equationSource coordinateAxis A [last, next, k, parent])) x =
      SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) oldRootJet)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next newest)
          (coordinateAxis newest)
          (equationSource coordinateAxis A [last, next, k, parent])) x
    have horder := atomsSatisfy_equationSource_order coordinateAxis A
      [last, next, k, parent]
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ 5)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next newest)
          (coordinateAxis newest)
          (equationSource coordinateAxis A [last, next, k, parent])) :=
      horder.directionalDerivative (SourceAtom.next newest)
        (coordinateAxis newest)
        (by
          intro atom hatom
          cases atom <;>
            simp only [SourceAtom.order, List.length_cons,
              List.length_nil] at hatom ⊢ <;> omega)
        (by
          intro atom hatom
          cases atom <;>
            simp only [SourceAtom.next, SourceAtom.order, List.length_cons,
              List.length_nil] at hatom ⊢ <;> omega)
    have heval := SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
      (U := Set.univ)
      (atomValue := atomValue (fun _ _ ↦ 0) rootJet)
      (atomValue' := atomValue (fun _ _ ↦ 0) oldRootJet)
      (hderivative.mono (by
        intro atom hatom
        cases atom with
        | load directions =>
            intro y _
            rfl
        | gradient j directions =>
            intro y _
            change (F.depthFiveRootGradientLevelData
                e c z package hcore).jetData.jet j directions
                (pairToArrow.symm y) =
              (F.rootGradientLevelData e c z).jetData.jet j directions
                (pairToArrow.symm y)
            rw [F.depthFiveRootGradientJet_eq_depthFour
              e c z package hcore j directions (by
                simpa [SourceAtom.order] using hatom)]))
    exact heval (Set.mem_univ x)
  filter_upwards [hG 0, hG 1] with x hx0 hx1
  intro hxCore
  change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (equationSource coordinateAxis A
        [newest, last, next, k, parent]) x = _
  rw [congrFun (eval_equationSource_cons coordinateAxis A
    (fun _ _ ↦ 0) rootJet [last, next, k, parent] newest) x]
  have hGy (j : Fin 2) : rootJet j [last, next, k, parent] x =
      parentState.gradient j x := by
    fin_cases j
    · exact hx0 hxCore
    · exact hx1 hxCore
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    Fin.sum_univ_two]
  rw [hGy 0, hGy 1]
  rw [hH 0 0, hH 1 0, hH 0 1, hH 1 1, hR]
  change _ = differentiatedSource coordinateAxis (coordinateAxis newest) A
    parentState.gradient parentState.hessian
    (F.physicalSourceExpressionDerivative e c z
      parent k next last newest) x
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    Fin.sum_univ_two]

/-- The literal retained depth-five source has the next weak derivative
selected by the absolute depth-five root jet. -/
theorem RootData.DepthFourPackage.depthFiveSource_weak_physicalExpression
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F.depthFiveSource e c z parent k next last newest)
      (F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
        parent k next last newest q)
      (coordinateAxis q) package.core :=
  (F.depthFivePhysicalSourceExpression_weak e c z package hcore
    parent k next last newest q).congr_ae_on
      (F.depthFivePhysicalSourceExpression_ae_eq_source
        e c z package hcore parent k next last newest)
      (.of_forall fun _ _ ↦ rfl)

/-- A seam-crossing cutoff gives the first-order approximation of the
literal depth-five source required by the next boundary energy cycle. -/
def RootData.DepthFourPackage.boundaryLocalizedDepthFiveSourceApprox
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
    (hcore : package.core ⊆ F.core)
    (parent k next last newest : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ package.core) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x *
        F.depthFiveSource e c z parent k next last newest x)
      (fun q x ↦
        η x * F.depthFivePhysicalSourceExpressionDerivative
            e c z package hcore parent k next last newest q x +
          F.depthFiveSource e c z parent k next last newest x *
            fderiv ℝ η x (coordinateAxis q)) := by
  let S := F.depthFiveSource e c z parent k next last newest
  let Sexpr := F.depthFivePhysicalSourceExpression e c z package hcore
    parent k next last newest
  let DF := F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
    parent k next last newest
  have hF : MemLp Sexpr 2 (volume.restrict upperHalfPlane) :=
    F.depthFivePhysicalSourceExpression_memLp e c z package hcore
      parent k next last newest
  have hDF (q : Fin 2) : MemLp (DF q) 2
      (volume.restrict upperHalfPlane) :=
    F.depthFivePhysicalSourceExpressionDerivative_memLp e c z package hcore
      parent k next last newest q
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
  have hsource := F.depthFivePhysicalSourceExpression_ae_eq_source
    e c z package hcore parent k next last newest
  have hvalueEq : (fun x ↦ η x * S x) =ᵐ[volume.restrict upperHalfPlane]
      (fun x ↦ η x * Sexpr x) := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    filter_upwards [ae_restrict_of_ae hsource,
      ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx hxupper
    by_cases hzero : η x = 0
    · simp [hzero]
    · have hxt : x ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hzero)
      have hs : Sexpr x = S x := hx (hηcore ⟨hxt, hxupper⟩)
      rw [hs]
  have hvalueF : MemLp (fun x ↦ η x * Sexpr x) 2
      (volume.restrict upperHalfPlane) := hηtop.fun_mul hF
  have hvalue : MemLp (fun x ↦ η x * S x) 2
      (volume.restrict upperHalfPlane) :=
    (memLp_congr_ae hvalueEq).mpr hvalueF
  have hsourceDerivativeProductEq (q : Fin 2) :
      (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q))
        =ᵐ[volume.restrict upperHalfPlane]
      (fun x ↦ Sexpr x * fderiv ℝ η x (coordinateAxis q)) := by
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
      have hs : Sexpr x = S x := hx (hηcore ⟨hxt, hxupper⟩)
      rw [hs]
  have hfirst (q : Fin 2) : MemLp
      (fun x ↦ η x * DF q x +
        S x * fderiv ℝ η x (coordinateAxis q)) 2
      (volume.restrict upperHalfPlane) := by
    have hleft : MemLp (fun x ↦ η x * DF q x) 2
        (volume.restrict upperHalfPlane) := hηtop.fun_mul (hDF q)
    have hrightF : MemLp
        (fun x ↦ Sexpr x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) := by
      simpa only [mul_comm] using (hηDtop q).fun_mul hF
    have hright : MemLp
        (fun x ↦ S x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) :=
      (memLp_congr_ae (hsourceDerivativeProductEq q)).mpr hrightF
    exact hleft.add hright
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (F.depthFiveSource_weak_physicalExpression e c z package hcore
      parent k next last newest)
    η hη hηc hηcore hvalue hfirst

/-- The retained equation and the newly proved source derivative form the
complete first source jet for every depth-five word.  This is precisely the
input expected by the next arbitrary reflection step. -/
def RootData.DepthFourPackage.depthFiveLocalEquationFirstJet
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryLocalEquationFirstJet A (package.level.state word)
      package.core := by
  let parent : Fin 2 := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail
      (DirectionWord.tail (DirectionWord.tail word))))
  let k : Fin 2 := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail (DirectionWord.tail word)))
  let next : Fin 2 := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail word))
  let last : Fin 2 := DirectionWord.head (DirectionWord.tail word)
  let newest : Fin 2 := DirectionWord.head word
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have ha (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) package.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num) |>.mono
          (fun x hx ↦
            HalfSpaceWithinApprox.open_upper_subset
              (data.core_upper
                (P.commonCore_parent e c z
                  (D.core_parent (F.core_parent (hcore hx))))))
  exact
    { source := F.depthFiveSource e c z parent k next last newest
      sourceDerivative :=
        F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
          parent k next last newest
      source_weak := fun q ↦
        F.depthFiveSource_weak_physicalExpression e c z package hcore
          parent k next last newest q
      equation := by
        intro phi hphi hphic hphiCore
        have H := package.successorEquation A
          (F.localEquationFirstJet e c z) hcore ha
          (DirectionWord.tail word) (DirectionWord.head word)
        simpa [BoundarySuccessorEquation,
          RootData.DepthFourPackage.depthFiveSource, A,
          parent, k, next, last, newest, transportedLevel,
          BoundaryReflectionPackage.level,
          RootData.DepthFourPackage.level,
          RootData.DepthFourPackage.localEquationFirstJet] using
            H phi hphi hphic hphiCore }

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveSource_weak_physicalExpression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveSource_weak_physicalExpression

end AxiomCheck
