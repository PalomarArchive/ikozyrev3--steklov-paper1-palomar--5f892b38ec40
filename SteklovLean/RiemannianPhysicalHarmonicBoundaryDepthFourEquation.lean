module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFour

@[expose] public section

/-!
# Retained equations for the depth-four reflected level

The depth-four states were constructed from local third-order jets.  Here we
retain the actual differentiated divergence equation for each of the sixteen
states.  The right-hand side differentiates the complete depth-three source,
including its coefficient contribution; no coefficient-derivative term is
dropped.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenGlobalWeakState
open VariableEllipticWeakJetState
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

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

/-- The full physical source in the equation obtained by differentiating a
depth-three state in direction `last`. -/
def RootData.DepthThreePackage.depthFourSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next last : Fin 2) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let state := transportedState (D.state e c z parent k next)
  differentiatedSource coordinateAxis (coordinateAxis last) A
    state.gradient state.hessian
    (D.physicalSourceExpressionDerivative e c z parent k next last)

/-- Paper-facing predicate for the exact physical equation carried by a
depth-four successor on a strict-upper core. -/
def RootData.DepthFourEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next last : Fin 2)
    (child : GlobalWeakH2State volume coordinateAxis)
    (U : Set CoordinatePlane) : Prop :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let source := D.depthFourSource e c z parent k next last
  ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ U →
    Integrable (fun x ↦ ∑ i,
      flux A child.gradient i x * fderiv ℝ φ x (coordinateAxis i)) volume ∧
    Integrable (fun x ↦ source x * φ x) volume ∧
    (∫ x, ∑ i, flux A child.gradient i x *
      fderiv ℝ φ x (coordinateAxis i)) =
      ∫ x, source x * φ x

/-- Every one of the sixteen reflected depth-four states retains the exact
once-more differentiated equation of its depth-three parent. -/
theorem RootData.DepthFourPackage.equation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    RootData.DepthFourEquation e c z D parent k next last
      (transportedState (F.state e c z parent k next last)) F.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parentState := transportedState (D.state e c z parent k next)
  let childState := transportedState (F.state e c z parent k next last)
  let ρ := P.depthThreeSource e c z parent k next
  let R := D.physicalSourceExpressionDerivative e c z parent k next last
  let source := differentiatedSource coordinateAxis (coordinateAxis last) A
    parentState.gradient parentState.hessian R
  have hA (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) F.core := by
    exact ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper (P.commonCore_parent e c z
          (D.core_parent (F.core_parent hx)))))
  have hparent (j i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (parentState.gradient j) (parentState.hessian j i)
        (coordinateAxis i) F.core :=
    (parentState.second j i).toOnLocallyL2
      (parentState.gradient_memLp j) (parentState.hessian_memLp j i)
  have hρ : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume ρ R
      (coordinateAxis last) F.core :=
    (D.depthThreeSource_weak_physicalExpression
      e c z parent k next last).restrict F.core_parent
  have horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ F.core →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (coordinateAxis i) *
        flux A parentState.gradient i x) = ∫ x, ψ x * ρ x := by
    intro ψ hψ hψc hψU
    have he := D.equation e c z parent k next ψ
      (hψ.of_le (by norm_num)) hψc (hψU.trans F.core_parent)
    have hflux (i : Fin 2) : MemLp (flux A parentState.gradient i) 2
        (volume.restrict (tsupport ψ)) := by
      have hmul (j : Fin 2) :=
        WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
          ((parentState.gradient_memLp j).restrict (tsupport ψ)) hψc
            (((hA i j).continuousOn).mono hψU)
      have hs := (hmul 0).add (hmul 1)
      convert hs using 1
      ext x
      simp only [flux, Fin.sum_univ_two, Pi.add_apply]
    have hterm (i : Fin 2) : Integrable
        (fun x ↦ flux A parentState.gradient i x *
          fderiv ℝ ψ x (coordinateAxis i)) volume :=
      WeakC1Tests.integrable_mul_fderiv_test (coordinateAxis i) (hflux i)
        (hψ.of_le (by norm_num)) hψc Subset.rfl
    calc
      _ = ∑ i : Fin 2, ∫ x, flux A parentState.gradient i x *
          fderiv ℝ ψ x (coordinateAxis i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
      _ = ∫ x, ∑ i : Fin 2, flux A parentState.gradient i x *
          fderiv ℝ ψ x (coordinateAxis i) := by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
      _ = ∫ x, ρ x * ψ x := he.2.2
      _ = ∫ x, ψ x * ρ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
  have hlocal := equationOnLocallyL2_smooth F.core_open coordinateAxis last
    A parentState.gradient parentState.hessian ρ R hA hparent hρ horig
  have hmixed (j : Fin 2) : parentState.hessian last j =ᵐ[volume]
      parentState.hessian j last :=
    (parentState.second last j).unique
      (mixedDerivative coordinateAxis parentState.gradient parentState.hessian
        parentState.first parentState.second last j)
      ((parentState.hessian_memLp last j).locallyIntegrable (by norm_num))
      ((parentState.hessian_memLp j last).locallyIntegrable (by norm_num))
  have hchild : ∀ᵐ x ∂volume, x ∈ F.core → ∀ j,
      childState.gradient j x = parentState.hessian j last x := by
    filter_upwards [hmixed 0, hmixed 1] with x hx0 hx1
    intro hxU j
    change (F.state e c z parent k next last).gradient j
        (pairToArrow.symm x) = parentState.hessian j last x
    rw [F.state_gradient e c z parent k next last j hxU]
    change parentState.hessian last j x = parentState.hessian j last x
    fin_cases j
    · exact hx0
    · exact hx1
  have htransfer :=
    VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one
      F.core_open coordinateAxis A
      (fun j ↦ parentState.hessian j last) childState.gradient source
      (fun i j ↦ (hA i j).continuousOn)
      childState.gradient_memLp hlocal.1 hchild hlocal.2
  intro φ hφ hφc hφU
  exact htransfer φ (hφ.of_le (by norm_num)) hφc hφU

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.equation

end AxiomCheck
