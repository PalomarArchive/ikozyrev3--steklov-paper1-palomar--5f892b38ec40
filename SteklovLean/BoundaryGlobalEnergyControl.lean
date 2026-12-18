module

public import SteklovLean.OriginalCompactEnergy
public import SteklovLean.BoundaryPhysicalMeasurePoincare
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryGlobalEnergyControl
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Boundary Poincare gives an actual initial compact neighbourhood controlled
by total original energy for all compactly supported zero-boundary C2 tests. -/
theorem exists_neighbourhood (F : C2Immersion (M := M) I) (k : M)
    (hk : k ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ B : Set M, IsCompact B ∧ k ∈ interior B ∧ ∃ C > 0,
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
        (∀ x ∈ (I).boundary M, f x = 0) →
        (∫ x in B, (f x)^2 ∂μ) ≤ C * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := by
  intro g instMetric instContinuous μ
  obtain ⟨s,hs,C,hC,hT,hcompact,hinterior,hbound⟩ :=
    BoundaryPhysicalMeasurePoincare.exists_rectangle e F k hk
  refine ⟨_,hcompact,hinterior,C,hC,?_⟩
  intro f hf hsupp hz
  apply (hbound f hf hz).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact setIntegral_le_integral (OriginalCompactEnergy.integrable_energy I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e) (hf.of_le (by norm_num)) hsupp)
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg _))

end SteklovLean.BoundaryGlobalEnergyControl

/-- info: 'SteklovLean.BoundaryGlobalEnergyControl.exists_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryGlobalEnergyControl.exists_neighbourhood
