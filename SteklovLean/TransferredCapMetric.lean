module

public import SteklovLean.NormalizedCapMetricCharts

@[expose] public section

/-! The actual full-cap metric transported through an installed Cartesian chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.TransferredCapMetric
open FlatCapSmoothRiemannianMetric FlatCapFullWarping ChartLinearCoordinates
open NormalizedCapMetricCharts TransferredOriginalMetric SmoothRiemannianMetricPullback
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (ℝ × ℝ) Z]
  [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ Z]
  (c : ℝ) (hc : 0 < c)
variable (A : OpenPartialHomeomorph Z Cartesian)
  (hAt : A.target = Metric.ball 0 (outerRadius c))
  (hmem : changeCoordinates A capCoordinates ∈ atlas (ℝ × ℝ) Z)

include hAt in
theorem target_eq : (changeCoordinates A capCoordinates).target = (chart c hc).target := by
  simp only [chart,changeCoordinates,OpenPartialHomeomorph.trans_target,hAt,cartesianChart_target,
    Metric.ball,dist_zero_right]

/-- Recover the exact Cartesian point in the original full disk. -/
def diskMap : Z → Disk c := originalMap (chart c hc) (changeCoordinates A capCoordinates)

include hAt in
theorem diskMap_val {z : Z} (hz : z ∈ A.source) : (diskMap c hc A z).val = A z := by
  apply capCoordinates.injective
  have hz' : z ∈ (changeCoordinates A capCoordinates).source := by
    simpa only [changeCoordinates_source] using hz
  have ht : (changeCoordinates A capCoordinates) z ∈ (chart c hc).target :=
    target_eq c hc A hAt ▸ (changeCoordinates A capCoordinates).mapsTo hz'
  exact (chart c hc).right_inv ht

include hAt hmem in
theorem diskMap_smooth :
    letI := diskChartedSpace c hc
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) ∞ (diskMap c hc A) A.source := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  have hh := originalMap_smooth 𝓘(ℝ,Cartesian) (chart c hc) (changeCoordinates A capCoordinates)
    (target_eq c hc A hAt) hmem (chart_smooth c hc).2
  simpa only [changeCoordinates_source,diskMap] using hh

include hAt hmem in
/-- In these disk tangent coordinates the recovered-point derivative is the
actual Cartesian chart derivative, not an unspecified coordinate isomorphism. -/
theorem diskMap_deriv {z : Z} (hz : z ∈ A.source) :
    letI := diskChartedSpace c hc
    mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) (diskMap c hc A) z =
      mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) A z := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  have hf := (diskMap_smooth c hc A hAt hmem).contMDiffAt (A.open_source.mem_nhds hz)
  have hv : MDifferentiableAt 𝓘(ℝ,Cartesian) 𝓘(ℝ,Cartesian)
      (Subtype.val : Disk c → Cartesian) (diskMap c hc A z) := by
    apply mdifferentiableAt_atlas (e := cartesianChart c hc)
    · apply chart_mem_atlas
    · rw [cartesianChart_source]; trivial
  have he : (Subtype.val ∘ diskMap c hc A) =ᶠ[𝓝 z] A := by
    filter_upwards [A.open_source.mem_nhds hz] with y hy
    exact diskMap_val c hc A hAt hy
  have hd := mfderiv_comp z hv (hf.mdifferentiableAt (by simp))
  rw [mfderiv_val c hc] at hd
  have hd' : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) (Subtype.val ∘ diskMap c hc A) z =
      mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) (diskMap c hc A) z := by
    exact hd.trans (by ext v; rfl)
  exact hd'.symm.trans he.mfderiv_eq

variable (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
  (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
  (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))

/-- Pull back the already constructed full-cap metric, including its center. -/
def inner (z : Z) : TangentSpace 𝓘(ℝ,ℝ × ℝ) z →L[ℝ]
    TangentSpace 𝓘(ℝ,ℝ × ℝ) z →L[ℝ] ℝ := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  exact localInner 𝓘(ℝ,Cartesian) (chart c hc) (changeCoordinates A capCoordinates)
    (capMetric φ c hc hφ hper hpos) z

include hAt hmem in
/-- Exact reading of the transported tensor through the literal Cartesian chart. -/
theorem inner_apply {z : Z} (hz : z ∈ A.source)
    (v w : TangentSpace 𝓘(ℝ,ℝ × ℝ) z) :
    inner c hc A φ hφ hper hpos z v w = FlatCapCartesianTensor.metricInner φ c (A z)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) A z v)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) A z w) := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  have hh := metricPullbackInner_apply (capMetric φ c hc hφ hper hpos)
    (diskMap c hc A) z v w
  change inner c hc A φ hφ hper hpos z v w =
    FlatCapCartesianTensor.metricInner φ c (diskMap c hc A z).val
      (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) (diskMap c hc A) z v)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Cartesian) (diskMap c hc A) z w) at hh
  rw [diskMap_val c hc A hAt hz,diskMap_deriv c hc A hAt hmem hz] at hh
  exact hh

include hAt hmem in
/-- All local descent properties follow from the concrete capMetric and
normalized chart, without assuming a metric on the attached space. -/
theorem properties :
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ × ℝ).prod 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) z
        (inner c hc A φ hφ hper hpos z)) A.source ∧
    ∀ z ∈ A.source,
      (∀ v w, inner c hc A φ hφ hper hpos z v w = inner c hc A φ hφ hper hpos z w v) ∧
      (∀ v, v ≠ 0 → 0 < inner c hc A φ hφ hper hpos z v v) ∧
      Bornology.IsVonNBounded ℝ
        {v : TangentSpace 𝓘(ℝ,ℝ × ℝ) z | inner c hc A φ hφ hper hpos z v v < 1} := by
  letI := diskChartedSpace c hc
  letI := diskIsManifold c hc
  let g := capMetric φ c hc hφ hper hpos
  have ht := target_eq c hc A hAt
  have hs := chart_smooth c hc
  constructor
  · have hh := localInner_smooth 𝓘(ℝ,Cartesian) (chart c hc)
      (changeCoordinates A capCoordinates) ht hmem hs.2 g
    simpa only [changeCoordinates_source,inner] using hh
  · intro z hz
    have hz' : z ∈ (changeCoordinates A capCoordinates).source := by
      simpa only [changeCoordinates_source] using hz
    exact ⟨localInner_symm 𝓘(ℝ,Cartesian) (chart c hc) (changeCoordinates A capCoordinates) g z,
      localInner_pos 𝓘(ℝ,Cartesian) (chart c hc) (changeCoordinates A capCoordinates) ht hmem hs.1 hs.2 g hz',
      localInner_bounded 𝓘(ℝ,Cartesian) (chart c hc) (changeCoordinates A capCoordinates) ht hmem hs.1 hs.2 g hz'⟩
include hAt hmem in
/-- Literal readings of the same disk give the same tensor on overlaps,
independently of the off-source values of either partial chart. -/
theorem agree (j : Metric.ball (0 : Cartesian) (outerRadius c) → Z)
    (hAs : A.source = range j) (hAr : ∀ p, A (j p) = p.val)
    (B : OpenPartialHomeomorph Z Cartesian)
    (hBt : B.target = Metric.ball 0 (outerRadius c))
    (hBmem : changeCoordinates B capCoordinates ∈ atlas (ℝ × ℝ) Z)
    (hBr : ∀ p, B (j p) = p.val)
    {z : Z} (hzA : z ∈ A.source) (hzB : z ∈ B.source) :
    inner c hc A φ hφ hper hpos z = inner c hc B φ hφ hper hpos z := by
  have he : (A : Z → Cartesian) =ᶠ[𝓝 z] B := by
    filter_upwards [A.open_source.mem_nhds hzA] with y hy
    rw [hAs] at hy
    obtain ⟨p,rfl⟩ := hy
    exact (hAr p).trans (hBr p).symm
  ext v w
  rw [inner_apply c hc A hAt hmem φ hφ hper hpos hzA,
    inner_apply c hc B hBt hBmem φ hφ hper hpos hzB,he.eq_of_nhds,he.mfderiv_eq]
  rfl

end SteklovLean.TransferredCapMetric

/-- info: 'SteklovLean.TransferredCapMetric.inner_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredCapMetric.inner_apply
/-- info: 'SteklovLean.TransferredCapMetric.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredCapMetric.properties

/-- info: 'SteklovLean.TransferredCapMetric.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredCapMetric.agree
