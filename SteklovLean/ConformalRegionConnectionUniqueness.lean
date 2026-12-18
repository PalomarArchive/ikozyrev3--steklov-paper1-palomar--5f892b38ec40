module

public import SteklovLean.CoordinateMetricConnectionUniqueness
public import SteklovLean.ConformalRegionMetricReading

@[expose] public section

/-! Independence of the actual intrinsic region connection from the chosen
smooth continuation, wherever the continued tensors agree on a set with
unique differential. This includes the boundary of an old half-rectangle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalRegionConnectionUniqueness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ClosableManifold
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance

variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)

/-- All connection properties here come from the installed actual region
metric, rather than from hypotheses on a supplied connection field. -/
theorem region_connection_data {x : Plane} (hx : x ∈ U) :
    DifferentiableAt ℝ (regionTensor U hU hne g centre) x ∧
    (∀ v w, regionTensor U hU hne g centre x v w = regionTensor U hU hne g centre x w v) ∧
    (∀ v : Plane, v ≠ 0 → 0 < regionTensor U hU hne g centre x v v) ∧
    (∀ v w, regionConnection U hU hne g centre x v w =
      regionConnection U hU hne g centre x w v) ∧
    ∀ u v w, fderiv ℝ (regionTensor U hU hne g centre) x u v w =
      regionTensor U hU hne g centre x (regionConnection U hU hne g centre x u v) w +
      regionTensor U hU hne g centre x v (regionConnection U hU hne g centre x u w) := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun q : U => TangentSpace 𝓘(ℝ, Plane) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun q : U => TangentSpace 𝓘(ℝ, Plane) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hx' : x ∈ chartU 𝓘(ℝ, Plane) centre := by
    rwa [region_chartU U hU hne centre]
  have hd := RiemannianCoordinateMetricTensor.hasFDerivAt_tensor
    𝓘(ℝ, Plane) (Basis.finTwoProd ℝ) centre hx'
  refine ⟨hd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · exact RiemannianCoordinateMetricTensor.tensor_symm
      𝓘(ℝ, Plane) (Basis.finTwoProd ℝ) centre x
  · intro v hv
    rw [regionTensor_apply U hU hne g centre ⟨x,hx⟩]
    exact g.pos _ _ hv
  · exact RiemannianCoordinateMetricTensor.connection_symm 𝓘(ℝ, Plane) centre hx'
  · intro u v w
    change fderiv ℝ (RiemannianCoordinateMetricTensor.tensor
      𝓘(ℝ, Plane) (Basis.finTwoProd ℝ) centre) x u v w = _
    rw [hd.fderiv]
    exact RiemannianCoordinateMetricTensor.coordinate_metric_compatible
      𝓘(ℝ, Plane) (Basis.finTwoProd ℝ) centre hx' u v w

variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
          letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
          ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
            (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)

/-- Equality of the continued metric on the old side determines equality of
its actual intrinsic connections, even if the continuation regions differ. -/
theorem regionConnection_eq_of_eqOn {S : Set Plane} {x : Plane}
    (hx : x ∈ S) (hSU : S ⊆ U) (hSV : S ⊆ V)
    (hu : UniqueDiffWithinAt ℝ S x)
    (heq : EqOn (regionTensor U hU hne g centre) (regionTensor V hV hneV gV centreV) S) :
    regionConnection U hU hne g centre x = regionConnection V hV hneV gV centreV x := by
  obtain ⟨hd, hs, hp, hsym, hc⟩ := region_connection_data U hU hne g centre (hSU hx)
  obtain ⟨hdV, _, _, hsymV, hcV⟩ := region_connection_data V hV hneV gV centreV (hSV hx)
  exact CoordinateMetricConnectionUniqueness.eq_of_metric_eqOn heq hx hu hd hdV
    _ _ hs hp hsym hsymV hc hcV

/-- At the seam, no equality on the new side is needed: the old half-rectangle
itself has unique differential in all planar directions. -/
theorem regionConnection_eq_on_old_rectangle {r : ℝ}
    (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hSV : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ V)
    (heq : EqOn (regionTensor U hU hne g centre) (regionTensor V hV hneV gV centreV)
      (Ioc (-r) 0 ×ˢ Ioo (-r) r)) :
    EqOn (regionConnection U hU hne g centre) (regionConnection V hV hneV gV centreV)
      (Ioc (-r) 0 ×ˢ Ioo (-r) r) := by
  intro x hx
  apply regionConnection_eq_of_eqOn U hU hne g centre V hV hneV gV centreV hx hSU hSV _ heq
  exact ((uniqueDiffOn_Ioc (-r) 0).prod (uniqueDiffOn_Ioo (-r) r)) x hx

end SteklovLean.ConformalRegionConnectionUniqueness

/-- info: 'SteklovLean.ConformalRegionConnectionUniqueness.region_connection_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionConnectionUniqueness.region_connection_data

/-- info: 'SteklovLean.ConformalRegionConnectionUniqueness.regionConnection_eq_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionConnectionUniqueness.regionConnection_eq_of_eqOn

/-- info: 'SteklovLean.ConformalRegionConnectionUniqueness.regionConnection_eq_on_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionConnectionUniqueness.regionConnection_eq_on_old_rectangle
