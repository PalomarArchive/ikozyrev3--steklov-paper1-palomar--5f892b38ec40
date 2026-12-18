module

public import SteklovLean.ConformalPhysicalNormalCoordinates

@[expose] public section

/-! Positive smooth angular coefficient of the actual continued metric
in a smooth normal chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalAngularMetric
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ClosableManifold
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance

/-- A smooth inverse makes the derivative of the forward chart injective. -/
theorem chart_fderiv_injective (φ : OpenPartialHomeomorph Plane Plane)
    (hf : ContDiffOn ℝ ∞ φ φ.source) (hi : ContDiffOn ℝ ∞ φ.symm φ.target)
    {p : Plane} (hp : p ∈ φ.source) : Function.Injective (fderiv ℝ φ p) := by
  have hd := (hf.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hdi := (hi.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  have he : (φ.symm ∘ φ) =ᶠ[𝓝 p] (id : Plane → Plane) := φ.eventually_left_inverse hp
  have hc : (fderiv ℝ φ.symm (φ p)).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ Plane := by
    rw [← (hdi.hasFDerivAt.comp p hd.hasFDerivAt).fderiv, he.fderiv_eq]
    exact fderiv_id
  intro v w hvw
  have h := congrArg (fderiv ℝ φ.symm (φ p)) hvw
  change ((fderiv ℝ φ.symm (φ p)).comp (fderiv ℝ φ p)) v =
    ((fderiv ℝ φ.symm (φ p)).comp (fderiv ℝ φ p)) w at h
  simpa only [hc, ContinuousLinearMap.id_apply] using h

variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)

theorem regionTensor_smooth : ContDiffOn ℝ ∞ (regionTensor U hU hne g centre) U := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  change ContDiffOn ℝ ∞
    (RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) centre) U
  unfold RiemannianCoordinateMetricTensor.tensor
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.smul_const
  apply (RiemannianSmoothChristoffel.smooth_gram 𝓘(ℝ, Plane)
    (Module.Basis.finTwoProd ℝ) centre i j).mono
  intro x hx
  apply chartU_subset_target 𝓘(ℝ, Plane) centre
  simpa only [region_chartU U hU hne centre] using hx

def angularCoeff (φ : Plane → Plane) (p : Plane) : ℝ :=
  regionTensor U hU hne g centre (φ p)
    (fderiv ℝ φ p (0, 1)) (fderiv ℝ φ p (0, 1))

theorem angularCoeff_smooth (φ : OpenPartialHomeomorph Plane Plane)
    (hf : ContDiffOn ℝ ∞ φ φ.source) (hmap : MapsTo φ φ.source U) :
    ContDiffOn ℝ ∞ (angularCoeff U hU hne g centre φ) φ.source := by
  have hd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ φ p ((0, 1) : Plane)) φ.source :=
    (hf.fderiv_of_isOpen φ.open_source (by simp)).clm_apply contDiffOn_const
  exact (((regionTensor_smooth U hU hne g centre).comp hf hmap).clm_apply hd).clm_apply hd

theorem angularCoeff_pos (φ : OpenPartialHomeomorph Plane Plane)
    (hf : ContDiffOn ℝ ∞ φ φ.source) (hi : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hmap : MapsTo φ φ.source U) {p : Plane} (hp : p ∈ φ.source) :
    0 < angularCoeff U hU hne g centre φ p := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  have hn : fderiv ℝ φ p ((0, 1) : Plane) ≠ 0 := by
    intro he
    have hh := chart_fderiv_injective φ hf hi hp
    have hz : ((0, 1) : Plane) = 0 := hh (by simpa using he)
    simpa using congrArg Prod.snd hz
  unfold angularCoeff
  rw [regionTensor_apply U hU hne g centre ⟨φ p, hmap hp⟩]
  exact g.pos _ _ hn

end SteklovLean.ConformalAngularMetric

/-- info: 'SteklovLean.ConformalAngularMetric.chart_fderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularMetric.chart_fderiv_injective

/-- info: 'SteklovLean.ConformalAngularMetric.regionTensor_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularMetric.regionTensor_smooth

/-- info: 'SteklovLean.ConformalAngularMetric.angularCoeff_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularMetric.angularCoeff_smooth

/-- info: 'SteklovLean.ConformalAngularMetric.angularCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularMetric.angularCoeff_pos
