module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthThree

@[expose] public section

/-!
# Retained equations for the depth-three reflected level

The depth-three states were constructed from local third-order jets.  Here we
retain the actual differentiated divergence equation for each of the eight
states.  The right-hand side differentiates the complete depth-two source,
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
depth-two grandchild in direction `next`. -/
def RootData.DepthTwoPackage.depthThreeSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k next : Fin 2) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let state := transportedState (P.state e c z parent k)
  differentiatedSource coordinateAxis (coordinateAxis next) A
    state.gradient state.hessian
    (P.boundaryGrandchildSourceDerivative e c z parent k next)

/-- Paper-facing predicate for the exact physical equation carried by a
depth-three successor on a strict-upper core. -/
def RootData.DepthThreeEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k next : Fin 2)
    (child : GlobalWeakH2State volume coordinateAxis)
    (U : Set CoordinatePlane) : Prop :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let source := P.depthThreeSource e c z parent k next
  ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ U →
    Integrable (fun x ↦ ∑ i,
      flux A child.gradient i x * fderiv ℝ φ x (coordinateAxis i)) volume ∧
    Integrable (fun x ↦ source x * φ x) volume ∧
    (∫ x, ∑ i, flux A child.gradient i x *
      fderiv ℝ φ x (coordinateAxis i)) =
      ∫ x, source x * φ x

/-- Every one of the eight reflected depth-three states retains the exact
once-more differentiated equation of its depth-two parent. -/
theorem RootData.DepthThreePackage.equation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    RootData.DepthThreeEquation e c z P parent k next
      (transportedState (D.state e c z parent k next)) D.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parentState := transportedState (P.state e c z parent k)
  let childState := transportedState (D.state e c z parent k next)
  let ρ := P.boundaryGrandchildSource e c z parent k
  let R := P.boundaryGrandchildSourceDerivative e c z parent k next
  let source := differentiatedSource coordinateAxis (coordinateAxis next) A
    parentState.gradient parentState.hessian R
  have hA (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) D.core := by
    exact ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper (P.commonCore_parent e c z (D.core_parent hx))))
  have hparent (j i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (parentState.gradient j) (parentState.hessian j i)
        (coordinateAxis i) D.core :=
    (parentState.second j i).toOnLocallyL2
      (parentState.gradient_memLp j) (parentState.hessian_memLp j i)
  have hρ : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume ρ R
      (coordinateAxis next) D.core :=
    (P.boundaryGrandchildSource_weak e c z parent k next).restrict
      D.core_parent
  have horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ D.core →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (coordinateAxis i) *
        flux A parentState.gradient i x) = ∫ x, ψ x * ρ x := by
    intro ψ hψ hψc hψU
    have he := P.grandchildEquation_arrow e c z parent k ψ
      (hψ.of_le (by norm_num)) hψc (hψU.trans D.core_parent)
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
  have hlocal := equationOnLocallyL2_smooth D.core_open coordinateAxis next
    A parentState.gradient parentState.hessian ρ R hA hparent hρ horig
  have hmixed (j : Fin 2) : parentState.hessian next j =ᵐ[volume]
      parentState.hessian j next :=
    (parentState.second next j).unique
      (mixedDerivative coordinateAxis parentState.gradient parentState.hessian
        parentState.first parentState.second next j)
      ((parentState.hessian_memLp next j).locallyIntegrable (by norm_num))
      ((parentState.hessian_memLp j next).locallyIntegrable (by norm_num))
  have hchild : ∀ᵐ x ∂volume, x ∈ D.core → ∀ j,
      childState.gradient j x = parentState.hessian j next x := by
    filter_upwards [hmixed 0, hmixed 1] with x hx0 hx1
    intro hxU j
    change (D.state e c z parent k next).gradient j
        (pairToArrow.symm x) = parentState.hessian j next x
    rw [D.state_gradient e c z parent k next j hxU]
    change parentState.hessian next j x = parentState.hessian j next x
    fin_cases j
    · exact hx0
    · exact hx1
  have htransfer :=
    VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one
      D.core_open coordinateAxis A
      (fun j ↦ parentState.hessian j next) childState.gradient source
      (fun i j ↦ (hA i j).continuousOn)
      childState.gradient_memLp hlocal.1 hchild hlocal.2
  intro φ hφ hφc hφU
  exact htransfer φ (hφ.of_le (by norm_num)) hφc hφU

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.equation

end AxiomCheck
