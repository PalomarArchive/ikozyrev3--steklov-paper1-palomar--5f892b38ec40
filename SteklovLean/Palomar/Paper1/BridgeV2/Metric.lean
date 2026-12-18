module
public import SteklovLean.Palomar.Paper1.BridgeV2.MetricCoordinates
public import SteklovLean.PositiveBilinearUnitBounded
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

def tensorInCoordinates (g : V2.Tensor (M := M)) (p q : M) :
    Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (g q)
    (SteklovLean.chartFrame I p q) (SteklovLean.chartFrame I p q)

theorem tensor_trivialization (g : V2.Tensor (M := M)) (p q : M)
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
      p ⟨q, g q⟩).2 = tensorInCoordinates g p q := by
  have hpInner : q ∈ (trivializationAt (Plane →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p).baseSet := by
    simp [hom_trivializationAt_baseSet, hq]
  ext v w
  rw [hom_trivializationAt_apply]
  change ((ContinuousLinearMap.inCoordinates Plane (TangentSpace I) (Plane →L[ℝ] ℝ)
    (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p q p q (g q)) v) w =
      g q (SteklovLean.chartFrame I p q v) (SteklovLean.chartFrame I p q w)
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p) hpInner]
  rw [hom_trivializationAt_apply]
  simp [SteklovLean.chartFrame_eq_symmL I hq, ContinuousLinearMap.inCoordinates]
  rfl

theorem tensor_coordinates_contMDiffAt (g : V2.Metric (M := M)) (p : M) :
    ContMDiffAt I 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
      (tensorInCoordinates g.tensor p) p := by
  have hchart : ContMDiffOn I 𝓘(ℝ, Plane) ∞
      (extChartAt I p) (extChartAt I p).source := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := p) (n := ∞))
  have hOn : ContMDiffOn I 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
      (formInChart g p ∘ (extChartAt I p)) (extChartAt I p).source :=
    (formInChart_contDiffOn g p).contMDiffOn.comp hchart
      (extChartAt I p).mapsTo
  have hAt := hOn.contMDiffAt ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p))
  have heq : tensorInCoordinates g.tensor p =ᶠ[𝓝 p]
      formInChart g p ∘ (extChartAt I p) := by
    filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)] with q hq
    dsimp only [Function.comp_apply]
    rw [formInChart_eq_frame g p ((extChartAt I p).map_source hq),
      (extChartAt I p).left_inv hq]
    rfl
  exact heq.contMDiffAt_iff.mpr hAt

def tangentModelEquiv (p : M) : TangentSpace I p ≃L[ℝ] Plane where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem metric_unit_isVonNBounded (g : V2.Metric (M := M)) (p : M) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace I p | g.tensor p v v < 1} := by
  let e := tangentModelEquiv p
  let B : Plane →L[ℝ] Plane →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp
    (g.tensor p) e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
  have hpos : ∀ v : Plane, v ≠ 0 → 0 < B v v := by
    intro v hv
    change 0 < g.tensor p (e.symm v) (e.symm v)
    apply g.positive p
    intro h
    apply hv
    apply e.symm.injective
    simpa only [map_zero] using h
  have hB := SteklovLean.positive_bilinear_unit_isVonNBounded B hpos
  have heq : e.symm '' {v : Plane | B v v < 1} =
      {v : TangentSpace I p | g.tensor p v v < 1} := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hv
      refine ⟨e v, ?_, e.symm_apply_apply v⟩
      simpa [B] using hv
  have himage := hB.image e.symm.toContinuousLinearMap
  change Bornology.IsVonNBounded ℝ (e.symm '' {v : Plane | B v v < 1}) at himage
  rw [heq] at himage
  exact himage

def nativeMetric (g : V2.Metric (M := M)) :
    ContMDiffRiemannianMetric I ∞ Plane (fun q : M ↦ TangentSpace I q) where
  inner := g.tensor
  symm := g.symmetric
  pos := g.positive
  isVonNBounded := metric_unit_isVonNBounded g
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    have heq : (fun q ↦ (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
        (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) p
        ⟨q, g.tensor q⟩).2) =ᶠ[𝓝 p] tensorInCoordinates g.tensor p := by
      filter_upwards [(chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds
        (mem_chart_source (EuclideanHalfSpace 2) p)] with q hq
      exact tensor_trivialization g.tensor p q hq
    exact heq.contMDiffAt_iff.mpr (tensor_coordinates_contMDiffAt g p)

@[simp] theorem nativeMetric_inner (g : V2.Metric (M := M)) (p : M)
    (v w : TangentSpace I p) : (nativeMetric g).inner p v w = g.tensor p v w := rfl
def nativeMetricOne (g : V2.Metric (M := M)) :
    ContMDiffRiemannianMetric I 1 Plane (fun q : M ↦ TangentSpace I q) :=
  { nativeMetric g with contMDiff := (nativeMetric g).contMDiff.of_le (by simp) }

@[simp] theorem nativeMetricOne_inner (g : V2.Metric (M := M)) (p : M)
    (v w : TangentSpace I p) : (nativeMetricOne g).inner p v w = g.tensor p v w := rfl
end Palomar.Paper1.BridgeV2
