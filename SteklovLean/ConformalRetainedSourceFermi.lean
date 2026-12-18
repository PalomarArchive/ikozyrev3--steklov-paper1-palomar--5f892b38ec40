module

public import SteklovLean.ConformalRetainedNormalForm
public import SteklovLean.ConformalSourceFermiWitness

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalRetainedSourceFermi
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

theorem exists_retained_source_fermi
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
           (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, ∀ v w : Plane,
             tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) =
               v.1 * w.1 + a p * v.2 * w.2) ∧
    ∃ (s : ℝ) (F : Plane → M) (G : M → Plane),
      (∀ p, F p = (extChartAt I c).symm (reflectedPoint b z (β p).1)) ∧
      0 < s ∧ ContDiffOn ℝ ∞ a (Ioo (-s) s ×ˢ Ioo (-s) s) ∧
      (∀ p ∈ Ioo (-s) s ×ˢ Ioo (-s) s, 0 < a p) ∧
      ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-s) 0 ×ˢ Ioo (-s) s) ∧
      InjOn F (Ioc (-s) 0 ×ˢ Ioo (-s) s) ∧
      (∀ θ ∈ Ioo (-s) s, F (0, θ) = physicalPoint e z c θ) ∧
      (∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s, F p ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s) ∈ 𝓝 ((extChartAt I c).symm z) ∧
      ContMDiffOn I 𝓘(ℝ, Plane) ∞ G (F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s)) ∧
      (∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s, G (F p) = p) ∧
      (∀ q ∈ F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s), F (G q) = q) ∧
      ∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s, ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-s) 0 ×ˢ Ioo (-s) s) p v)
          (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-s) 0 ×ˢ Ioo (-s) s) p w) =
          v.1*w.1 + a p*v.2*w.2) := by
  obtain ⟨ε,A,B,C,U,hU,hne,h0,ρ,hρ,hρε,hρsub,hρU,hρmap,hε,hA,hB,hC,hg⟩ :=
    ConformalRetainedNormalForm.exists_retained_normal_form e z c hz hboundary
  refine ⟨ε,A,B,C,U,hU,hne,h0,ρ,hρ,hρε,hρsub,hρU,hρmap,hε,hA,hB,hC,?_⟩
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g,W,β,φ,r,hmetric,hW,h0W,hβ,hinit,hode,hφ,hφ0,hsub,hf,hi,hr,hrε,hrect,hparam,
    a,ha,hapos,hform⟩ := hg
  have hcoords := ConformalSourceFermiWitness.from_normal_form
    e z c hz hboundary ε A B C hε hA hB hC W β φ r a h0W hβ hinit
    (fun p hp => (hode p hp).2.fst) hφ hφ0 hsub hf hi hr ha hapos hform
  exact ⟨g,W,β,φ,r,hmetric,hW,h0W,hβ,hinit,hode,hφ,hφ0,hsub,hf,hi,hr,hrε,hrect,hparam,
    a,ha,hapos,hform,hcoords⟩

end SteklovLean.ConformalRetainedSourceFermi

/-- info: 'SteklovLean.ConformalRetainedSourceFermi.exists_retained_source_fermi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRetainedSourceFermi.exists_retained_source_fermi
