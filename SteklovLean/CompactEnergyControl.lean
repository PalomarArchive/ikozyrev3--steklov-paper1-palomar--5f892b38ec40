module

public import SteklovLean.ComponentEnergyControl
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.BoundaryGlobalEnergyControl
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompactEnergyControl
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

/-- Every compact set in boundary-touching components has its original L2
mass controlled by total Dirichlet energy, with the constant chosen before all
compactly supported zero-boundary C2 tests. -/
theorem exists_bound (F : C2Immersion (M := M) I) {K : Set M} (hK : IsCompact K)
    (hcomponent : ∀ k ∈ K, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      (∀ x ∈ (I).boundary M, f x = 0) →
      (∫ x in K, (f x)^2 ∂μ) ≤ C * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := by
  intro g instMetric instContinuous μ
  classical
  have H := fun k : K ↦ ComponentEnergyControl.exists_neighbourhood e F k (hcomponent k k.property)
  choose B hB hkB C hC hbound using H
  have hcover : K ⊆ ⋃ k : K, interior (B k) := by
    intro k hk
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,hkB ⟨k,hk⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun k : K ↦ interior (B k))
    (fun _ ↦ isOpen_interior) hcover
  have hsB : K ⊆ ⋃ k ∈ s, B k := hs.trans (iUnion₂_mono (fun k hk ↦ interior_subset))
  have hsum : 0 ≤ ∑ k ∈ s, C k := Finset.sum_nonneg (fun k _ ↦ (hC k).le)
  refine ⟨1 + ∑ k ∈ s, C k,by positivity,?_⟩
  intro f hf hsupp hz
  letI : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hmass := CompactCoverIntegral.integral_le_sum (μ := μ) s B hB
    (fun x ↦ (f x)^2) (hf.continuous.pow 2) (fun x ↦ sq_nonneg _) hsB
  have hsumBound := Finset.sum_le_sum (s := s) (fun k hk ↦ hbound k f hf hsupp hz)
  have he : 0 ≤ ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := integral_nonneg (fun x ↦ sq_nonneg _)
  calc
    _ ≤ ∑ k ∈ s, ∫ x in B k, (f x)^2 ∂μ := hmass
    _ ≤ ∑ k ∈ s, C k * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := hsumBound
    _ = (∑ k ∈ s, C k) * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := by rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith

end SteklovLean.CompactEnergyControl

/-- info: 'SteklovLean.CompactEnergyControl.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactEnergyControl.exists_bound
