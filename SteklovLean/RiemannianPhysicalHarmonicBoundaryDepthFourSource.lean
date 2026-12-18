module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourEquation

@[expose] public section

/-!
# Recursive source semantics at boundary depth four

This module evaluates the complete order-four source in the physical absolute
root jet and supplies its closed-half-plane `L²` and weak interfaces.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenGlobalWeakState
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

/-- Every root-gradient representative actually used by the depth-four
source and its first derivative is globally `L²` in pair coordinates.  The
claim is special to the assembled geometric tower: the top slot at each
successive depth is the Hessian of a genuine global weak `H²` state. -/
theorem RootData.DepthFourPackage.pairRootGradientJet_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 5) :
    MemLp ((F.rootGradientLevelData e c z).jetData.jet j directions) 2
      volume := by
  rcases directions with _ | ⟨q, directions⟩
  · rw [(F.rootGradientLevelData e c z).jetData.gradient_eq]
    exact data.state.gradient_memLp j
  · rcases directions with _ | ⟨r, directions⟩
    · rw [(F.rootGradientLevelData e c z).jetData.hessian_eq]
      exact data.state.hessian_memLp j q
    · rcases directions with _ | ⟨s, directions⟩
      · rw [F.rootGradientJet_eq_depthThree e c z j [q, r] (by simp)]
        rw [D.rootGradientJet_eq_depthTwo e c z j [q, r] (by simp)]
        rw [P.rootGradientJet_eq_initial e c z j [q, r] (by simp)]
        rw [(RootData.initialGradientLevel e c z data).top_hessian_eq
          j q [r] (by simp)]
        exact (((RootData.initialGradientLevel e c z data).level.state
          ⟨[r], by simp⟩).hessian_memLp j q)
      · rcases directions with _ | ⟨t, directions⟩
        · rw [F.rootGradientJet_eq_depthThree e c z j [q, r, s] (by simp)]
          rw [D.rootGradientJet_eq_depthTwo e c z j [q, r, s] (by simp)]
          rw [(P.rootGradientLevelData e c z).top_hessian_eq
            j q [r, s] (by simp)]
          exact (((P.rootGradientLevelData e c z).level.state
            ⟨[r, s], by simp⟩).hessian_memLp j q)
        · rcases directions with _ | ⟨u, directions⟩
          · rw [F.rootGradientJet_eq_depthThree e c z
              j [q, r, s, t] (by simp)]
            rw [(D.rootGradientLevelData e c z).top_hessian_eq
              j q [r, s, t] (by simp)]
            exact (((D.rootGradientLevelData e c z).level.state
              ⟨[r, s, t], by simp⟩).hessian_memLp j q)
          · rcases directions with _ | ⟨v, directions⟩
            · rw [(F.rootGradientLevelData e c z).top_hessian_eq
                j q [r, s, t, u] (by simp)]
              exact (((F.rootGradientLevelData e c z).level.state
                ⟨[r, s, t, u], by simp⟩).hessian_memLp j q)
            · simp only [List.length_cons] at hlength
              omega

/-- The same finite root jet has the required closed-half-plane `L²`
control after transport to the physical boundary coordinates. -/
theorem RootData.DepthFourPackage.physicalRootGradientJet_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 5) :
    MemLp
      ((F.rootGradientLevelData e c z).jetData.jet j directions ∘
        pairToArrow.symm) 2 (volume.restrict upperHalfPlane) := by
  exact ((F.pairRootGradientJet_memLp e c z j directions hlength).comp_measurePreserving
    (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane

/-- All atoms that can occur in the order-four recursive source or its
first formal derivative have genuine physical closed-half-plane `L²`
representatives.  The original load jet is identically zero. -/
theorem RootData.DepthFourPackage.physicalRootAtom_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (atom : SourceAtom)
    (horder : atom.order ≤ 5) :
    MemLp
      (atomValue (fun _ _ ↦ 0)
        (fun j directions ↦
          (F.rootGradientLevelData e c z).jetData.jet j directions ∘
            pairToArrow.symm) atom)
      2 (volume.restrict upperHalfPlane) := by
  cases atom with
  | load directions => exact MemLp.zero
  | gradient j directions =>
      exact F.physicalRootGradientJet_memLp e c z j directions horder

/-- Physical-coordinate evaluation of the recursive order-four source in
the transported absolute root jet. -/
def RootData.DepthFourPackage.physicalSourceExpression
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (parent k next last : Fin 2) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource coordinateAxis A [last, next, k, parent])

/-- Its next physical formal derivative in a coordinate direction. -/
def RootData.DepthFourPackage.physicalSourceExpressionDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last q : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A [last, next, k, parent]))

/-- The physical recursive expression has the formal derivative selected by
the genuine depth-four absolute jet. -/
theorem RootData.DepthFourPackage.physicalSourceExpression_weak
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F.physicalSourceExpression e c z parent k next last)
      (F.physicalSourceExpressionDerivative e c z parent k next last q)
      (coordinateAxis q) F.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  let loadJet : List (Fin 2) → CoordinatePlane → ℝ := fun _ _ ↦ 0
  have ha (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) F.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper
          (P.commonCore_parent e c z
            (D.core_parent (F.core_parent hx)))))
  have horder := atomsSatisfy_equationSource_order coordinateAxis A
    [last, next, k, parent]
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume F.core
      (atomValue loadJet rootJet) (SourceAtom.next q) (coordinateAxis q)
      (equationSource coordinateAxis A [last, next, k, parent]) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
            (coordinateAxis q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact F.physicalRootGradientJet_weak e c z j q directions
            (by simpa using hatom))
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    F.core_open coordinateAxis A ha loadJet rootJet [last, next, k, parent] q hatoms

/-- The complete physical order-four source expression is `L²` up to the
boundary. -/
theorem RootData.DepthFourPackage.physicalSourceExpression_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (parent k next last : Fin 2) :
    MemLp (F.physicalSourceExpression e c z parent k next last) 2
      (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · exact (atomsSatisfy_equationSource_order coordinateAxis A
      [last, next, k, parent]).mono (by
        intro atom horder
        apply F.physicalRootAtom_memLp e c z atom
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
      [last, next, k, parent]

/-- Both first derivatives of the complete physical order-four source
expression are `L²` on the closed upper half-plane. -/
theorem RootData.DepthFourPackage.physicalSourceExpressionDerivative_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last q : Fin 2) :
    MemLp (F.physicalSourceExpressionDerivative e c z parent k next last q) 2
      (volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · have horder := atomsSatisfy_equationSource_order coordinateAxis A
      [last, next, k, parent]
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ 5)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
          (coordinateAxis q) (equationSource coordinateAxis A
            [last, next, k, parent])) :=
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
      exact F.physicalRootAtom_memLp e c z atom h)
  · exact coefficientsMemLpTop_directionalDerivative_equationSource A
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z data.coefficientCutoff_compact i j)
      (fun i j ↦ RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j)
      [last, next, k, parent] q

/-- The recursive order-four expression is the literal retained source of
the depth-four equation almost everywhere on its common physical core. -/
theorem RootData.DepthFourPackage.physicalSourceExpression_ae_eq_depthFourSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      F.physicalSourceExpression e c z parent k next last x =
        D.depthFourSource e c z parent k next last x := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  let oldRootJet := fun j directions ↦
    (D.rootGradientLevelData e c z).jetData.jet j directions ∘
      pairToArrow.symm
  let parentPair := D.state e c z parent k next
  let grandparentPair := P.state e c z parent k
  let parentState := transportedState parentPair
  have hG (j : Fin 2) : ∀ᵐ x ∂volume, x ∈ F.core →
      rootJet j [next, k, parent] x = parentState.gradient j x := by
    have hmixed : grandparentPair.hessian next j =ᵐ[volume]
        grandparentPair.hessian j next :=
      (grandparentPair.second next j).unique
        (mixedDerivative (Basis.finTwoProd ℝ) grandparentPair.gradient
          grandparentPair.hessian grandparentPair.first
          grandparentPair.second next j)
        ((grandparentPair.hessian_memLp next j).locallyIntegrable
          (by norm_num))
        ((grandparentPair.hessian_memLp j next).locallyIntegrable
          (by norm_num))
    have hp : MeasurePreserving
        (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume :=
      volume_preserving_finTwoArrow ℝ
    have hpull := hp.quasiMeasurePreserving.ae hmixed
    filter_upwards [hpull] with x hx
    intro hxF
    change (F.rootGradientLevelData e c z).jetData.jet
        j [next, k, parent] (pairToArrow.symm x) =
      parentPair.gradient j (pairToArrow.symm x)
    rw [F.rootGradientJet_eq_depthThree e c z
      j [next, k, parent] (by simp)]
    rw [D.rootGradientJet_eq_depthTwo e c z
      j [next, k, parent] (by simp)]
    rw [(P.rootGradientLevelData e c z).top_hessian_eq
      j next [k, parent] (by simp)]
    change grandparentPair.hessian j next (pairToArrow.symm x) = _
    rw [← hx]
    rw [D.state_gradient e c z parent k next j (F.core_parent hxF)]
    rfl
  have hH (j i : Fin 2) : rootJet j [i, next, k, parent] =
      parentState.hessian j i := by
    change ((F.rootGradientLevelData e c z).jetData.jet
      j [i, next, k, parent]) ∘ pairToArrow.symm = _
    rw [F.rootGradientJet_eq_depthThree e c z
      j [i, next, k, parent] (by simp)]
    rw [(D.rootGradientLevelData e c z).top_hessian_eq
      j i [next, k, parent] (by simp)]
    fin_cases parent <;> fin_cases k <;> fin_cases next <;> rfl
  have hR : SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (SmoothLinearExpr.directionalDerivative (SourceAtom.next last)
        (coordinateAxis last)
        (equationSource coordinateAxis A [next, k, parent])) =
      D.physicalSourceExpressionDerivative e c z parent k next last := by
    apply funext
    intro x
    change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next last)
          (coordinateAxis last)
          (equationSource coordinateAxis A [next, k, parent])) x =
      SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) oldRootJet)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next last)
          (coordinateAxis last)
          (equationSource coordinateAxis A [next, k, parent])) x
    have horder := atomsSatisfy_equationSource_order coordinateAxis A
      [next, k, parent]
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ 4)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next last)
          (coordinateAxis last)
          (equationSource coordinateAxis A [next, k, parent])) :=
      horder.directionalDerivative (SourceAtom.next last)
        (coordinateAxis last)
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
            change (F.rootGradientLevelData e c z).jetData.jet j directions
                (pairToArrow.symm y) =
              (D.rootGradientLevelData e c z).jetData.jet j directions
                (pairToArrow.symm y)
            rw [F.rootGradientJet_eq_depthThree e c z j directions (by
              simpa [SourceAtom.order] using hatom)]))
    exact heval (Set.mem_univ x)
  filter_upwards [hG 0, hG 1] with x hx0 hx1
  intro hxF
  change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (equationSource coordinateAxis A [last, next, k, parent]) x = _
  rw [congrFun (eval_equationSource_cons coordinateAxis A
    (fun _ _ ↦ 0) rootJet [next, k, parent] last) x]
  have hGy (j : Fin 2) : rootJet j [next, k, parent] x =
      parentState.gradient j x := by
    fin_cases j
    · exact hx0 hxF
    · exact hx1 hxF
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    Fin.sum_univ_two]
  rw [hGy 0, hGy 1]
  rw [hH 0 0, hH 1 0, hH 0 1, hH 1 1, hR]
  change _ = differentiatedSource coordinateAxis (coordinateAxis last) A
    parentState.gradient parentState.hessian
    (D.physicalSourceExpressionDerivative e c z parent k next last) x
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    Fin.sum_univ_two]

/-- The literal retained depth-four source has the full next weak derivative
selected by the absolute depth-four root jet. -/
theorem RootData.DepthFourPackage.depthFourSource_weak_physicalExpression
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (D.depthFourSource e c z parent k next last)
      (F.physicalSourceExpressionDerivative e c z parent k next last q)
      (coordinateAxis q) F.core :=
  (F.physicalSourceExpression_weak e c z parent k next last q).congr_ae_on
    (F.physicalSourceExpression_ae_eq_depthFourSource
      e c z parent k next last)
    (.of_forall fun _ _ ↦ rfl)


/-- A cutoff crossing the physical seam produces the first-order smooth
approximation of the complete depth-four source required by the next
boundary energy cycle. -/
def RootData.DepthFourPackage.boundaryLocalizedDepthFourSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ F.core) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * D.depthFourSource e c z parent k next last x)
      (fun q x ↦
        η x * F.physicalSourceExpressionDerivative e c z parent k next last q x +
        D.depthFourSource e c z parent k next last x *
          fderiv ℝ η x (coordinateAxis q)) := by
  let S := D.depthFourSource e c z parent k next last
  let Sexpr := F.physicalSourceExpression e c z parent k next last
  let DF := F.physicalSourceExpressionDerivative e c z parent k next last
  have hF : MemLp Sexpr 2 (volume.restrict upperHalfPlane) :=
    F.physicalSourceExpression_memLp e c z parent k next last
  have hDF (q : Fin 2) : MemLp (DF q) 2
      (volume.restrict upperHalfPlane) :=
    F.physicalSourceExpressionDerivative_memLp e c z parent k next last q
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
    F.physicalSourceExpression_ae_eq_depthFourSource e c z parent k next last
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
    (F.depthFourSource_weak_physicalExpression e c z parent k next last)
    η hη hηc hηcore hvalue hfirst


end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalSourceExpression_ae_eq_depthFourSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalSourceExpression_ae_eq_depthFourSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFourSource_weak_physicalExpression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFourSource_weak_physicalExpression

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.boundaryLocalizedDepthFourSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.boundaryLocalizedDepthFourSourceApprox

end AxiomCheck
