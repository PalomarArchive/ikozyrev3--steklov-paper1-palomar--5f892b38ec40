module

public import SteklovLean.FlatCapSmoothRiemannianMetric
public import SteklovLean.ChartLinearCoordinates
public import SteklovLean.TransferredOriginalMetric

@[expose] public section

/-! Canonical cap metric charts in the common real-pair atlas model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.NormalizedCapMetricCharts
open FlatCapSmoothRiemannianMetric FlatCapFullWarping ChartLinearCoordinates
abbrev Cartesian := WithLp 2 (ℝ × ℝ)

/-- The actual global Cartesian chart of the already metrized full disk. -/
def cartesianChart (c : ℝ) (hc : 0 < c) : OpenPartialHomeomorph (Disk c) Cartesian := by
  letI := diskChartedSpace c hc
  exact chartAt Cartesian (⟨0,by simp only [norm_zero,outerRadius]; linarith⟩ : Disk c)

@[simp] theorem cartesianChart_apply (c : ℝ) (hc : 0 < c) (p : Disk c) :
    cartesianChart c hc p = p.val := rfl

@[simp] theorem cartesianChart_source (c : ℝ) (hc : 0 < c) :
    (cartesianChart c hc).source = univ := rfl

@[simp] theorem cartesianChart_target (c : ℝ) (hc : 0 < c) :
    (cartesianChart c hc).target = {x : Cartesian | ‖x‖ < outerRadius c} := by
  change (Subtype.val : Disk c → Cartesian) '' univ = _
  rw [image_univ,Subtype.range_coe]
  rfl

/-- Coordinate normalization leaves the cap itself and its metric unchanged. -/
def chart (c : ℝ) (hc : 0 < c) : OpenPartialHomeomorph (Disk c) (ℝ × ℝ) :=
  changeCoordinates (cartesianChart c hc) capCoordinates

@[simp] theorem chart_apply (c : ℝ) (hc : 0 < c) (p : Disk c) :
    chart c hc p = capCoordinates p.val := rfl

@[simp] theorem chart_source (c : ℝ) (hc : 0 < c) : (chart c hc).source = univ := by
  simp only [chart,changeCoordinates_source,cartesianChart_source]

/-- Both normalized chart directions are smooth in the SAME singleton atlas
used to define capMetric. -/
theorem chart_smooth (c : ℝ) (hc : 0 < c) :
    letI := diskChartedSpace c hc
    letI := diskIsManifold c hc
    ContMDiffOn 𝓘(ℝ,Cartesian) 𝓘(ℝ,ℝ × ℝ) ∞ (chart c hc) (chart c hc).source ∧
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) ∞ (chart c hc).symm (chart c hc).target := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  have hm : cartesianChart c hc ∈ atlas Cartesian (Disk c) := by
    apply chart_mem_atlas
  have hs := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ,Cartesian))
    (IsManifold.subset_maximalAtlas (n := ∞) hm)
  have hi := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ,Cartesian))
    (IsManifold.subset_maximalAtlas (n := ∞) hm)
  constructor
  · simp only [chart,changeCoordinates_source]
    change ContMDiffOn 𝓘(ℝ,Cartesian) 𝓘(ℝ,ℝ × ℝ) ∞
      (capCoordinates ∘ cartesianChart c hc) (cartesianChart c hc).source
    exact capCoordinates.contDiff.contMDiff.comp_contMDiffOn hs
  · exact hi.comp capCoordinates.symm.contDiff.contMDiff.contMDiffOn (fun y hy => hy.2)

/-- The tangent coordinates used by capMetric are literally Cartesian. -/
theorem mfderiv_val (c : ℝ) (hc : 0 < c) (p : Disk c) :
    letI := diskChartedSpace c hc
    letI := diskIsManifold c hc
    mfderiv 𝓘(ℝ,Cartesian) 𝓘(ℝ,Cartesian) (Subtype.val : Disk c → Cartesian) p =
      ContinuousLinearMap.id ℝ Cartesian := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  exact mfderiv_extChartAt_self (I := 𝓘(ℝ,Cartesian)) (x := p)

/-- A literal Cartesian disk chart in the attached atlas retains all inputs
for transport of capMetric, including its original smooth inverse. -/
theorem chartDataAt {Z : Type*} [TopologicalSpace Z] [ChartedSpace (ℝ × ℝ) Z]
    (c : ℝ) (hc : 0 < c) (j : Disk c → Z)
    (A : OpenPartialHomeomorph Z Cartesian)
    (hAs : A.source = range j)
    (hAt : A.target = {x : Cartesian | ‖x‖ < outerRadius c})
    (hAr : ∀ p, A (j p) = p.val)
    (hmem : changeCoordinates A capCoordinates ∈ atlas (ℝ × ℝ) Z)
    {z : Z} (hz : z ∈ A.source) :
    letI := diskChartedSpace c hc
    TransferredOriginalMetric.ChartDataAt 𝓘(ℝ,Cartesian) j z := by
  letI := diskChartedSpace c hc
  refine ⟨chart c hc,changeCoordinates A capCoordinates,?_,hmem,?_,?_,?_,
    (chart_smooth c hc).1,(chart_smooth c hc).2⟩
  · simpa only [changeCoordinates_source] using hz
  · simp only [changeCoordinates_source,chart_source,image_univ,hAs]
  · simp only [chart,changeCoordinates,OpenPartialHomeomorph.trans_target,hAt,cartesianChart_target]
  · intro p _
    change capCoordinates (A (j p)) = capCoordinates p.val
    rw [hAr p]

/-- Identify the norm-inequality disk used by capMetric with the literal
open ball used by the physical cap inclusion. This preserves every point. -/
def diskToBall (c : ℝ) : Disk c ≃ₜ Metric.ball (0 : Cartesian) (outerRadius c) :=
  Homeomorph.setCongr (by ext x; simp only [Metric.mem_ball,dist_zero_right]; rfl)

@[simp] theorem diskToBall_val (c : ℝ) (p : Disk c) : (diskToBall c p).val = p.val := rfl

/-- Adapter for the literal open-ball map occurring in the source atlas. -/
theorem chartDataAt_ball {Z : Type*} [TopologicalSpace Z] [ChartedSpace (ℝ × ℝ) Z]
    (c : ℝ) (hc : 0 < c) (j : Metric.ball (0 : Cartesian) (outerRadius c) → Z)
    (A : OpenPartialHomeomorph Z Cartesian)
    (hAs : A.source = range j) (hAt : A.target = Metric.ball 0 (outerRadius c))
    (hAr : ∀ p, A (j p) = p.val)
    (hmem : changeCoordinates A capCoordinates ∈ atlas (ℝ × ℝ) Z)
    {z : Z} (hz : z ∈ A.source) :
    letI := diskChartedSpace c hc
    TransferredOriginalMetric.ChartDataAt 𝓘(ℝ,Cartesian) (j ∘ diskToBall c) z := by
  apply chartDataAt c hc (j ∘ diskToBall c) A ?_ ?_ ?_ hmem hz
  · rw [(diskToBall c).surjective.range_comp]
    exact hAs
  · simpa only [Metric.ball,dist_zero_right] using hAt
  · intro p
    exact hAr (diskToBall c p)

end SteklovLean.NormalizedCapMetricCharts

/-- info: 'SteklovLean.NormalizedCapMetricCharts.chartDataAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalizedCapMetricCharts.chartDataAt

/-- info: 'SteklovLean.NormalizedCapMetricCharts.chartDataAt_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalizedCapMetricCharts.chartDataAt_ball
