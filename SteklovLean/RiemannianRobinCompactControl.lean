module

public import SteklovLean.RiemannianBoundaryRobinEnergy
public import SteklovLean.RiemannianRobinComponentControl
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.RiemannianInteriorOpenOverlap
public import SteklovLean.RiemannianInteriorMeasureOverlap
public import SteklovLean.RiemannianInteriorRectangleIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianRobinCompactControl
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open RiemannianChartArea
open BoundaryInteriorAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every compact set in components meeting the boundary has its physical L2
mass controlled by intrinsic gradient energy plus actual global boundary L2 mass.
The constant is uniform over all compactly supported C2 scalars, with no zero trace. -/
theorem exists_bound (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M)) {K : Set M} (hK : IsCompact K)
    (hcomponent : ∀ k ∈ K, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e A g hb
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      (∫ x in K, (f x)^2 ∂μ) ≤ C * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν) := by
  intro instMetric instContinuous μ ν
  classical
  have H := fun k : K ↦ RiemannianRobinComponentControl.exists_neighbourhood e g A hb k (hcomponent k k.property)
  choose B hB hkB C hC hbound using H
  have hcover : K ⊆ ⋃ k : K, interior (B k) := by
    intro k hk
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,hkB ⟨k,hk⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun k : K ↦ interior (B k))
    (fun _ ↦ isOpen_interior) hcover
  have hsB : K ⊆ ⋃ k ∈ s, B k := hs.trans (iUnion₂_mono (fun k hk ↦ interior_subset))
  have hsum : 0 ≤ ∑ k ∈ s, C k := Finset.sum_nonneg (fun k _ ↦ (hC k).le)
  refine ⟨1 + ∑ k ∈ s, C k,by positivity,?_⟩
  intro f hf hsupp
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hmass := CompactCoverIntegral.integral_le_sum (μ := μ) s B hB
    (fun x ↦ (f x)^2) (hf.continuous.pow 2) (fun x ↦ sq_nonneg _) hsB
  have hsumBound := Finset.sum_le_sum (s := s) (fun k hk ↦ hbound k f hf hsupp)
  have he : 0 ≤ ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := integral_nonneg (fun x ↦ sq_nonneg _)
  have ht : 0 ≤ ∫ x, (f x)^2 ∂ν := integral_nonneg (fun _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ k ∈ s, ∫ x in B k, (f x)^2 ∂μ := hmass
    _ ≤ ∑ k ∈ s, C k * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν) := hsumBound
    _ = (∑ k ∈ s, C k) * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν) := by rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith

end SteklovLean.RiemannianRobinCompactControl

/-- info: 'SteklovLean.RiemannianRobinCompactControl.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinCompactControl.exists_bound
