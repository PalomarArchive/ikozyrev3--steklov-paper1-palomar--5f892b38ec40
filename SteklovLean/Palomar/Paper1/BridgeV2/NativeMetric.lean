module
public import SteklovLean.Palomar.Paper1.BridgeV2.Metric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Manifold Bundle Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

theorem native_tensor_coordinates_contMDiffOn
    (g : ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q)) (p : M) :
    ContMDiffOn I 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
      (tensorInCoordinates g.inner p) (extChartAt I p).source := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : NormedAddCommGroup (Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  intro q hq
  have hqChart : q ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    simpa only [extChartAt_source] using hq
  let e := trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) p
  have hbase : q ∈ e.baseSet := by
    simp [e, hom_trivializationAt_baseSet, hqChart]
  have hTriv : ContMDiffAt I 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
      (fun z ↦ (e ⟨z, g.inner z⟩).2) q :=
    (e.contMDiffAt_section_iff (IB := I) (n := ∞) hbase).mp (g.contMDiff q)
  have heq : tensorInCoordinates g.inner p =ᶠ[𝓝 q]
      (fun z ↦ (e ⟨z, g.inner z⟩).2) := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds hqChart] with z hz
    exact (tensor_trivialization g.inner p z hz).symm
  exact (heq.contMDiffAt_iff.mpr hTriv).contMDiffWithinAt

theorem native_components_contDiffOn
    (g : ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q))
    (p : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ V2.metricInChart g.inner p x i j) (extChartAt I p).target := by
  have hC : ContDiffOn ℝ ∞
      (tensorInCoordinates g.inner p ∘ (extChartAt I p).symm) (extChartAt I p).target :=
    ((native_tensor_coordinates_contMDiffOn g p).comp
      (contMDiffOn_extChartAt_symm p) (extChartAt I p).mapsTo_symm).contDiffOn
  have hScalar : ContDiffOn ℝ ∞
      (fun x ↦ tensorInCoordinates g.inner p ((extChartAt I p).symm x)
        (planeBasis i) (planeBasis j)) (extChartAt I p).target :=
    (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  apply hScalar.congr
  intro x hx
  change g.inner ((extChartAt I p).symm x)
      (mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (range I) x (planeBasis i))
      (mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (range I) x (planeBasis j)) = _
  rw [inverse_chart_derivative_eq_frame p hx]
  rfl

def challengeMetric
    (g : ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q)) :
    V2.Metric (M := M) where
  tensor := g.inner
  symmetric := g.symm
  positive := g.pos
  smooth := native_components_contDiffOn g

@[simp] theorem challengeMetric_tensor
    (g : ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q))
    (p : M) (v w : TangentSpace I p) :
    (challengeMetric g).tensor p v w = g.inner p v w := rfl

@[simp] theorem nativeMetric_challengeMetric
    (g : ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q)) :
    nativeMetric (challengeMetric g) = g := rfl

@[simp] theorem challengeMetric_nativeMetric (g : V2.Metric (M := M)) :
    challengeMetric (nativeMetric g) = g := rfl
end Palomar.Paper1.BridgeV2
