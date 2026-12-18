module

public import SteklovLean.ConformalPhysicalNormalForm
public import SteklovLean.ConformalPhysicalContinuationUniqueness

@[expose] public section

/-! Retain coordinate domains for cross-chart comparison in the same source-constructed normal form. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalRetainedNormalForm
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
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



variable (z : E) (c : M)







theorem exists_retained_radius (hz : z ∈ (extChartAt I c).target)
    (hboundary : z ∈ frontier (range I)) {U : Set Plane}
    (hU : IsOpen U) (h0 : (0,0) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ ⊆ Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ ⊆ U) ∧
      MapsTo (reflectedPoint b z) (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ) (extChartAt I c).target := by
  obtain ⟨δ,hδ,hd⟩ := exists_physical_rectangle e c hz hboundary
  obtain ⟨ρ,hρ,hρε,hρδ,hρU⟩ :=
    ConformalPhysicalContinuationUniqueness.exists_common_rectangle hU hU h0 h0 hε hδ
  refine ⟨ρ,hρ,hρε,?_,?_,?_⟩
  · intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  · intro p hp
    exact (hρU ⟨⟨hp.1.1.le,by linarith [hp.1.2]⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩).1
  · intro p hp
    apply hd
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩

/-- The SAME constructed metric, phase flow, local chart and Gauss metric form
are retained together with all source coordinate domains needed for comparison. -/
theorem exists_retained_normal_form
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
      (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U),
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ ⊆ Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ ⊆ U) ∧
      MapsTo (reflectedPoint b z) (Ioc (-ρ) 0 ×ˢ Ioo (-ρ) ρ) (extChartAt I c).target ∧
      0 < ε ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
         (W : Set Plane) (β : Plane → Plane × Plane) (φ : OpenPartialHomeomorph Plane Plane)
         (r : ℝ),
         (∀ p : U, g.inner p = tensor A B C p.1) ∧
         IsOpen W ∧ (0, 0) ∈ W ∧ ContDiffOn ℝ ∞ β W ∧
         (∀ θ : ℝ, (0, θ) ∈ W → β (0, θ) = initialPhase e z c θ) ∧
         (∀ p ∈ W, (β p).1 ∈ U ∧ HasDerivAt (fun s => β (s, p.2))
           ((β p).2, -(regionConnection U hU hne g ⟨(0, 0), h0⟩
             (β p).1 (β p).2 (β p).2)) p.1) ∧
         (φ : Plane → Plane) = (fun p => (β p).1) ∧
         (0, 0) ∈ φ.source ∧ φ.source ⊆ W ∧
         ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
         0 < r ∧ r < ε ∧ (Icc (-r) r ×ˢ Icc (-r) r ⊆ φ.source) ∧
         (Icc (-r) r ⊆ parameterDomain e z c) ∧
         ∃ a : Plane → ℝ, ContDiffOn ℝ ∞ a φ.source ∧
           (∀ p ∈ φ.source, 0 < a p) ∧
           ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, ∀ v w : Plane,
             tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) =
               v.1 * w.1 + a p * v.2 * w.2) := by
  obtain ⟨ε,A,B,C,U,hU,hne,h0,hε,hA,hB,hC,hg⟩ :=
    ConformalPhysicalNormalForm.exists_physical_normal_form e z c hz hboundary
  obtain ⟨ρ,hρ,hρε,hsub,hρU,hmap⟩ := exists_retained_radius e z c hz hboundary hU h0 hε
  exact ⟨ε,A,B,C,U,hU,hne,h0,ρ,hρ,hρε,hsub,hρU,hmap,hε,hA,hB,hC,hg⟩

end SteklovLean.ConformalRetainedNormalForm

/-- info: 'SteklovLean.ConformalRetainedNormalForm.exists_retained_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRetainedNormalForm.exists_retained_radius

/-- info: 'SteklovLean.ConformalRetainedNormalForm.exists_retained_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRetainedNormalForm.exists_retained_normal_form
