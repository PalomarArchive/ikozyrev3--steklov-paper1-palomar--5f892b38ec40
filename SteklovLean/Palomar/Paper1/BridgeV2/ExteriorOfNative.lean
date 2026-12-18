module
public import SteklovLean.Palomar.Paper1.BridgeV2.ExteriorGeometry
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (F : C2Immersion n (M := M) I)
  (hinner : ∀ p v w, G.metric.tensor p v w =
    inner ℝ (ambientDifferential F p v) (ambientDifferential F p w))

include hinner in
theorem physicalConormal_eq_immersion (p : M) : physicalConormal G p =
    HigherCodimensionImmersionChartConormal.conormal F
      HigherCodimensionStandardExteriorFBMS.standardBasis p p := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
  let b := basis2
  have hp := mem_chart_source (EuclideanHalfSpace 2) p
  have hg (i j : Fin 2) : chartGram I b p p i j =
      HigherCodimensionImmersionChartConormal.metricCoeff F b p i j p := by
    rw [RiemannianChartConormal.gram_inner I b p p hp]
    change G.metric.tensor p (ImmersionChartConormal.axis b p i p)
      (ImmersionChartConormal.axis b p j p) = _
    rw [hinner]
    rfl
  have hc : RiemannianChartConormal.conormal I b p p =
      HigherCodimensionImmersionChartConormal.conormal F b p p := by
    unfold RiemannianChartConormal.conormal RiemannianChartConormal.normalScale
      RiemannianChartConormal.rawConormal RiemannianChartConormal.normalEnergy
      RiemannianChartConormal.correction HigherCodimensionImmersionChartConormal.conormal
      HigherCodimensionImmersionChartConormal.normalScale HigherCodimensionImmersionChartConormal.rawConormal
      HigherCodimensionImmersionChartConormal.normalEnergy HigherCodimensionImmersionChartConormal.correction
    simp only [hg]
    rfl
  change RiemannianChartConormal.conormal I basis2 p p = _
  rw [hc]
  change HigherCodimensionImmersionChartConormal.conormal F basis2 p p = _
  rw [basis2_eq_halfSpaceBasis]

def exteriorOfNative (E : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS F) :
    V2.Exterior G n where
  position := F.toFun
  smooth := E.smooth
  immersion := F.isImmersion.mfderiv_injective (by norm_num)
  proper := E.proper
  induced := hinner
  exterior := E.exterior
  boundary_eq := fun p ↦ (E.sphere_preimage p).symm
  minimal := by
    intro i
    apply (isHarmonic_iff_intrinsic G.metric _).mpr
    refine ⟨(EuclideanSpace.proj i).contDiff.contMDiff.comp E.smooth,?_⟩
    have hm : nativeMetricOne G.metric = pullbackContMDiffRiemannianMetric F := by
      apply metric_inner_ext
      funext p
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      change G.metric.tensor p v w = pullbackInner F p v w
      rw [pullbackInner_apply]
      exact hinner p v w
    intro p
    rw [hm]
    have hh := (HigherCodimensionIntrinsicMinimality.pointwiseMinimalAt_iff_coordinates_harmonic
      F E.surface_dim p).mp (E.minimal p) i
    exact hh
  free_boundary := by
    intro p
    refine ⟨physicalConormal G p,physicalConormal_isConormal G p,?_⟩
    rw [physicalConormal_eq_immersion G F hinner]
    exact (E.boundaryPointData p p.property).ambientDifferential_outwardConormal_eq_neg_position
end Palomar.Paper1.BridgeV2
