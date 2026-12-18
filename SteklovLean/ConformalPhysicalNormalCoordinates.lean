module

public import SteklovLean.ConformalNormalRectangle
public import SteklovLean.ConformalNormalGauss

@[expose] public section

/-! Physical existence of normal coordinates and their Gauss metric
identities. All metric, flow, chart and rectangle witnesses are constructed
from the original boundary geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalNormalCoordinates
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalSmoothNormalChart ConformalNormalRectangle ConformalNormalGauss
open ConformalFermiMixedVariation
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





/-- A physical source boundary point constructs the continued metric and
one smooth normal chart with its derived normal metric coefficients. -/
theorem exists_physical_normal_coordinates
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
      (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U),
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
         ∀ s ∈ Ioo (-r) r, ∀ θ ∈ Ioo (-r) r,
           tensor A B C (β (s, θ)).1
             (normalField (fun p => (β p).1) s θ)
             (normalField (fun p => (β p).1) s θ) = 1 ∧
           tensor A B C (β (s, θ)).1
             (normalField (fun p => (β p).1) s θ)
             (angularField (fun p => (β p).1) s θ) = 0) := by
  obtain ⟨ε, A, B, C, U, hU, hne, hε, h0, hA, hB, hC, hg⟩ :=
    exists_physical_smooth_metric e c hz hboundary
  refine ⟨ε, A, B, C, U, hU, hne, h0, hε, hA, hB, hC, ?_⟩
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g, hmetric⟩ := hg
  obtain ⟨W, β, hW, h0W, hβ, hinit, hode, φ, hφ, hφ0, hsub, hf, hi⟩ :=
    exists_smooth_normal_chart e z c hz hboundary U hU hne h0 g
  obtain ⟨r, hr, hrε, hrect, hparam⟩ :=
    exists_normal_rectangle e z c hz hboundary φ hφ0 hε
  refine ⟨g, W, β, φ, r, hmetric, hW, h0W, hβ, hinit, hode,
    hφ, hφ0, hsub, hf, hi, hr, hrε, hrect, hparam, ?_⟩
  have ho : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hrectW : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W := by
    intro p hp
    exact hsub (hrect ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
  have hseam (θ : ℝ) (hθ : θ ∈ Ioo (-r) r) :
      ((0, θ) : Plane) ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
    constructor <;> constructor <;> dsimp <;> linarith [hθ.1, hθ.2]
  intro s hs θ hθ
  exact normal_metric_coefficients e z c U hU hne g A B C hmetric ⟨(0, 0), h0⟩
    hinit hode hW hβ isOpen_Ioo (convex_Ioo (-r) r).isPreconnected isOpen_Ioo ho
    hrectW (fun η hη => hparam ⟨hη.1.le, hη.2.le⟩)
    (fun η hη => hA (hseam η hη)) (fun η hη => hB (hseam η hη))
    (fun η hη => hC (hseam η hη)) hs hθ

end SteklovLean.ConformalPhysicalNormalCoordinates

/-- info: 'SteklovLean.ConformalPhysicalNormalCoordinates.exists_physical_normal_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalCoordinates.exists_physical_normal_coordinates
