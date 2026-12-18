module

public import SteklovLean.RiemannianBoundarySourceBaseInvariant
public import SteklovLean.RiemannianPhysicalHarmonicBoundarySmooth

@[expose] public section

/-!
# Sourced boundary bootstrap from the initial finite jet

The source invariant begins at level zero. A single physical H³ family and
zero value trace construct its first reflection package. The generalized
successor then reaches every finite order and the existing Sobolev endpoint.
The geometric root used below supplies only the metric localization; its
state is independent of the sourced solution's base state.
-/

noncomputable section
open Bundle Manifold MeasureTheory Module Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport HalfSpaceFiniteReflectionSobolev
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BoundaryRegularityStage

/-- A sourced order-zero invariant and its actual finite H³ family give a
first boundary stage. The reflection is chosen inside the equation carrier. -/
theorem exists_zero
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane} {center : CoordinatePlane}
    (invariant : BoundaryExpressionLevelInvariant 0 a state U
      (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state)
      (transportedLevel
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level))
    (family : BoundaryFiniteJetFamily 0
      (transportedLevel
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level) center)
    (trace : TangentialTraceInvariant 0
      (transportedLevel
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level))
    {W : Set CoordinatePlane} (hW : IsOpen W) (hcenter : center ∈ W)
    (hWU : W ∩ openUpperHalfPlane ⊆ U) :
    Nonempty (BoundaryRegularityStage 0 a state center) := by
  obtain ⟨package, hcore⟩ := BoundaryReflectionPackage.nonemptyWithin family hW hcenter
  exact ⟨
    { U := U
      root := FiniteGradientLevelData.base state
      level := transportedLevel
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level
      invariant := invariant
      package := package
      core_subset := fun x hx ↦ hWU ⟨hcore hx, package.core_upper hx⟩
      trace := trace }⟩

end BoundaryRegularityStage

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

/-- The sourced recursion reaches a smooth representative from a finite
initial stage. The geometry packet may come from a different reference
state; no zero source condition is imposed on `state` or `stage`. -/
theorem BoundaryRegularityStage.exists_smooth_from_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (geometry : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {state : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (stage : BoundaryRegularityStage 0
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z geometry.coefficientCutoff) state (T z)) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) (T z) ∈ O ∧ Continuous r ∧
      (fun y ↦ (transportedState state).value
        ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) (T z)) := by
  have hstages (order : ℕ) : Nonempty (BoundaryRegularityStage
      (5 + 2 * (order + 1))
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z geometry.coefficientCutoff) state (T z)) := by
    simpa only [Nat.zero_add] using
      stage.exists_iterate e c z geometry (5 + 2 * (order + 1))
  apply exists_contDiffWithinAt_infty_of_boundaryRegularityStages
    (fun order ↦ Classical.choice (hstages order))
  exact HalfSpaceEnergyLift.center_mem_upper e z geometry.center_boundary
    (frontier_subset_closure geometry.center_boundary |> fun h ↦
      (ModelWithCorners.isClosed_range I).closure_eq ▸ h)

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_smooth_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_smooth_from_zero
