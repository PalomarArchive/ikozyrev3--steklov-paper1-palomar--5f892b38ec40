module

public import SteklovLean.ConformalReflectedInitialNormal
public import SteklovLean.ConformalExtendedMetricTensor

@[expose] public section

/-! Exact transfer of source normal identities to the continued metric.
Only coefficient agreement is used; no normal identity for the new metric
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalExtendedNormalMetric
open ProductHalfPlaneC1Splice RiemannianChartConormal ConformalSourceMetricExtension
open ConformalExtendedMetricTensor ConformalReflectedInitialNormal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)


/-- Equality of coefficients gives equality of the full bilinear metric. -/
theorem tensor_eq_source (z : E) (p : Plane) (A B C : Plane → ℝ)
    (hA : A p = entry I b c z 0 0 p)
    (hB : B p = -entry I b c z 0 1 p)
    (hC : C p = entry I b c z 1 1 p) (v w : Plane) :
    tensor A B C p v w =
      chartMetric I c ((extChartAt I c).symm (reflectedPoint b z p))
        (reflectedVector b v) (reflectedVector b w) := by
  rw [tensor_apply, reflected_metric_reading, hA, hB, hC]
  ring

/-- The actual continued tensor inherits unit normal and orthogonality
at every old-side point where its coefficients agree with the source. -/
theorem normal_metric_identities (z : E) (p : Plane) (A B C : Plane → ℝ)
    (hp : reflectedPoint b z p ∈ (extChartAt I c).target)
    (hA : A p = entry I b c z 0 0 p)
    (hB : B p = -entry I b c z 0 1 p)
    (hC : C p = entry I b c z 1 1 p) :
    let q := (extChartAt I c).symm (reflectedPoint b z p)
    tensor A B C p (normal I b c q) (normal I b c q) = 1 ∧
      ∀ a : ℝ, tensor A B C p (normal I b c q) (0, a) = 0 := by
  dsimp only
  have hq : (extChartAt I c).symm (reflectedPoint b z p) ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hp
  constructor
  · rw [tensor_eq_source I b c z p A B C hA hB hC]
    exact source_unit I b c _ hq
  · intro a
    rw [tensor_eq_source I b c z p A B C hA hB hC]
    exact source_orthogonal I b c _ hq a

end SteklovLean.ConformalExtendedNormalMetric

/-- info: 'SteklovLean.ConformalExtendedNormalMetric.tensor_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedNormalMetric.tensor_eq_source

/-- info: 'SteklovLean.ConformalExtendedNormalMetric.normal_metric_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedNormalMetric.normal_metric_identities

namespace SteklovLean.ConformalPhysicalNormalMetric
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalReflectedInitialNormal
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- The source geometry constructs a smooth continued metric whose inner
product at the seam already has the correct normal initial data. -/
theorem exists_metric_with_normal (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
      (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U),
      0 < ε ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
          (fun p : U => TangentSpace 𝓘(ℝ, Plane) p),
         (∀ p : U, g.inner p = tensor A B C p.1) ∧
         let n := normal I b c ((extChartAt I c).symm z)
         g.inner ⟨(0, 0), h0⟩ n n = 1 ∧
           ∀ a : ℝ, g.inner ⟨(0, 0), h0⟩ n (0, a) = 0) := by
  obtain ⟨ε, A, B, C, U, hU, hne, hε, h0, hA, hB, hC, hg⟩ :=
    exists_physical_smooth_metric e c hz hboundary
  refine ⟨ε, A, B, C, U, hU, hne, h0, hε, hA, hB, hC, ?_⟩
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g, hg⟩ := hg
  refine ⟨g, hg, ?_⟩
  have hm : ((0, 0) : Plane) ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
    constructor <;> constructor <;> dsimp <;> linarith
  have ht : reflectedPoint b z (0, 0) ∈ (extChartAt I c).target := by
    simpa [reflectedPoint] using hz
  have hi := ConformalExtendedNormalMetric.normal_metric_identities I b c z (0, 0)
    A B C ht (hA hm) (hB hm) (hC hm)
  simpa only [hg, reflectedPoint, zero_smul, sub_zero, add_zero, TangentSpace] using hi

end SteklovLean.ConformalPhysicalNormalMetric

/-- info: 'SteklovLean.ConformalPhysicalNormalMetric.exists_metric_with_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalMetric.exists_metric_with_normal
