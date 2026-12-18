module
public import SteklovLean.Palomar.Paper1.BridgeV2.ExtrinsicMetric
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalDerivative
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace Palomar.Paper1.BridgeV2
open SteklovLean HigherCodimensionImmersionChartConormal HigherCodimensionImmersionInducedMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n)
theorem surface_conormal_eq (b : Module.Basis (Fin 2) ℝ Plane) (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
    RiemannianChartConormal.conormal I b c p =
      conormal (surfaceC2Immersion S) b c p := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
  have hg (i j : Fin 2) : chartGram I b c p i j =
      metricCoeff (surfaceC2Immersion S) b c i j p := by
    rw [RiemannianChartConormal.gram_inner I b c p hp]
    change G.metric.tensor p (ImmersionChartConormal.axis b c i p)
      (ImmersionChartConormal.axis b c j p) = _
    rw [S.induced]
    rfl
  unfold RiemannianChartConormal.conormal RiemannianChartConormal.normalScale
    RiemannianChartConormal.rawConormal RiemannianChartConormal.normalEnergy
    RiemannianChartConormal.correction conormal normalScale rawConormal normalEnergy correction
  simp only [hg]
  rfl

theorem immersion_conormal_eq (p : M) :
    conormal (surfaceC2Immersion S) HigherCodimensionStandardExteriorFBMS.standardBasis p p =
      physicalConormal G p := by
  unfold physicalConormal
  rw [basis2_eq_halfSpaceBasis]
  exact (surface_conormal_eq S _ p p (mem_chart_source (EuclideanHalfSpace 2) p)).symm

theorem surface_freeBoundary_orthogonal (p : M) (hp : p ∈ I.boundary M)
    (w : EuclideanSpace ℝ (Fin n)) (hw : inner ℝ (S.position p) w = 0) :
    inner ℝ (ambientDifferential (surfaceC2Immersion S) p
      (conormal (surfaceC2Immersion S) HigherCodimensionStandardExteriorFBMS.standardBasis p p)) w = 0 := by
  obtain ⟨v,hv,hF⟩ := S.free_boundary ⟨p,hp⟩
  have he := (isConormal_iff G ⟨p,hp⟩ v).mp hv
  rw [he] at hF
  rw [immersion_conormal_eq]
  change inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S.position p
    (physicalConormal G p)) w = 0
  rw [hF,inner_neg_left,hw,neg_zero]

theorem surfaceExteriorFBMS : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS (surfaceC2Immersion S) where
  smooth := S.smooth
  proper := S.proper
  surface_dim := by simp [HigherCodimensionStandardExteriorFBMS.Model2]
  minimal := surface_isMinimal S _
  exterior := S.exterior
  sphere_preimage := fun p ↦ (S.boundary_eq p).symm
  freeBoundary_orthogonal := surface_freeBoundary_orthogonal S
  boundary_on_component := G.component_boundary
end Palomar.Paper1.BridgeV2
