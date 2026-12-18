module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot
public import SteklovLean.HalfSpaceWithinApprox

@[expose] public section

/-!
# Geometric localization independent of the sourced solution

The identically zero solution constructs a reference geometric root for any
smooth metric and boundary chart. The generic sourced recursion uses its
metric cutoff and carriers, with an independent base state for the solution.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter
open scoped ContDiff Manifold ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletOddExtension
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceLocalEquationNormalInversion
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation
open RiemannianBoundaryJetRetainedEquation
open VariableEllipticSourceExpression WeakSmoothLinearExpression WeakDeriv

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T

/-- The geometric packet needed by the sourced recursion exists from the
metric and boundary chart alone. Its auxiliary reference solution is zero. -/
theorem exists_referenceGeometry
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I)) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    Nonempty (RootData e c z (f := fun _ ↦ 0)
      (g := HalfSpaceWithinGreen.withinPartial (fun _ ↦ 0))
      (h := fun i ↦ HalfSpaceWithinGreen.withinPartial
        (HalfSpaceWithinGreen.withinPartial (fun _ ↦ 0) i))) := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let base := HalfSpaceWithinApprox.interiorApprox
    (f := fun _ : CoordinatePlane ↦ (0 : ℝ)) contDiffOn_const HasCompactSupport.zero
  have hzero (i : Fin 2) :
      HalfSpaceWithinGreen.withinPartial (fun _ : CoordinatePlane ↦ (0 : ℝ)) i =
        (fun _ ↦ 0) := by
    funext x
    simp [HalfSpaceWithinGreen.withinPartial]
  refine exists_root e c z metric hz hzb base
    (HalfSpaceWithinApprox.valueTrace_interiorApprox contDiffOn_const HasCompactSupport.zero)
    (K₀ := ∅) isCompact_empty ?_ (fun _ ↦ 0) ?_ ?_
  · exact Filter.Eventually.of_forall fun x _ ↦ by
      simp only [hzero]
      simp [HalfSpaceDirichletOddExtension.oddExtendValue,
        HalfSpaceDirichletOddExtension.oddExtendFirst,
        HalfSpaceDirichletOddExtension.oddJetExtension,
        HalfSpaceDirichletOddExtension.oddLowerJet, HalfSpaceWithinGreen.withinPartial]
  · intro v
    simp
  · intro x hx hxchart j
    simp [HalfSpaceWithinGreen.withinPartial,
      InvariantFieldChartLimits.gradientFieldChartReading]
    rfl

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_referenceGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_referenceGeometry
