module

public import SteklovLean.SeamMetricChartRestriction
public import SteklovLean.OpenRegionMetricCharts
public import SteklovLean.MaximalChartMetricTransfer

@[expose] public section

/-! Transfer the genuine two-sided strip metric to the attached tangent bundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.TransferredSeamMetric
abbrev Plane := ℝ × ℝ
open FlatCapFullFermiMetric ConformalExtendedMetricTensor
open TransferredOriginalMetric SmoothRiemannianMetricPullback
theorem region_nonempty (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    (FlatCapFullFermiMetric.strip ε c).Nonempty :=
  ⟨(0,0),FlatCapFullFermiMetric.seam_mem_strip hε hc 0⟩

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
  (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
variable (e : OpenPartialHomeomorph Plane Z) (heU : e.source ⊆ (FlatCapFullFermiMetric.strip ε c))
  (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ Z)

def sourceChart : OpenPartialHomeomorph (FlatCapFullFermiMetric.strip ε c) Plane :=
  OpenRegionMetricCharts.restriction (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc) e.source e.open_source

include heU in
theorem sourceChart_target : (sourceChart ε c hε hc e).target = e.source :=
  OpenRegionMetricCharts.restriction_target (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc) e.source e.open_source heU

def regionMap : Z → (FlatCapFullFermiMetric.strip ε c) := originalMap (sourceChart ε c hε hc e) e.symm

include heU in
theorem regionMap_val {z : Z} (hz : z ∈ e.target) : (regionMap ε c hε hc e z).val = e.symm z := by
  have ht : e.symm z ∈ (sourceChart ε c hε hc e).target := by
    rw [sourceChart_target ε c hε hc e heU]
    exact e.mapsTo_symm hz
  exact (sourceChart ε c hε hc e).right_inv ht

include heU he in
theorem regionMap_smooth :
    letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
    ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (regionMap ε c hε hc e) e.target := by
  letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  letI := regionIsManifold (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  exact MaximalChartMetricTransfer.map_smooth 𝓘(ℝ,Plane) (sourceChart ε c hε hc e) e.symm
    (sourceChart_target ε c hε hc e heU).symm he
    (OpenRegionMetricCharts.restriction_smooth (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc) e.source e.open_source).2

include heU he in
theorem regionMap_deriv {z : Z} (hz : z ∈ e.target) :
    letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (regionMap ε c hε hc e) z =
      mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z := by
  letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  letI := regionIsManifold (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  have hf := (regionMap_smooth ε c hε hc e heU he).contMDiffAt (e.open_target.mem_nhds hz)
  have hv : MDifferentiableAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane)
      (Subtype.val : (FlatCapFullFermiMetric.strip ε c) → Plane) (regionMap ε c hε hc e z) := by
    apply mdifferentiableAt_atlas (e := OpenRegionMetricCharts.chart (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc))
    · apply chart_mem_atlas
    · rw [OpenRegionMetricCharts.chart_source]; trivial
  have hfun : (Subtype.val ∘ regionMap ε c hε hc e) =ᶠ[𝓝 z] e.symm := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact regionMap_val ε c hε hc e heU hy
  have hd := mfderiv_comp z hv (hf.mdifferentiableAt (by simp))
  rw [OpenRegionMetricCharts.mfderiv_val (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)] at hd
  have hd' : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (Subtype.val ∘ regionMap ε c hε hc e) z =
      mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (regionMap ε c hε hc e) z :=
    hd.trans (by ext v; rfl)
  exact hd'.symm.trans hfun.mfderiv_eq

variable (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
  (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
  (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))

def inner (z : Z) : TangentSpace 𝓘(ℝ,Plane) z →L[ℝ] TangentSpace 𝓘(ℝ,Plane) z →L[ℝ] ℝ := by
  letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  letI := regionIsManifold (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  exact localInner 𝓘(ℝ,Plane) (sourceChart ε c hε hc e) e.symm
    (FlatCapFullFermiMetric.metric φ ε c hε hc hφ hold hnew) z

include heU he in
/-- The attached tensor has the exact Fermi-coordinate formula with the
actual inverse seam differential. -/
theorem inner_apply {z : Z} (hz : z ∈ e.target) (v w : TangentSpace 𝓘(ℝ,Plane) z) :
    inner ε c hε hc e φ hφ hold hnew z v w =
      FlatCapFullFermiMetric.tensor φ c (e.symm z)
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z v)
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) e.symm z w) := by
  letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  letI := regionIsManifold (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  have hh := metricPullbackInner_apply (FlatCapFullFermiMetric.metric φ ε c hε hc hφ hold hnew)
    (regionMap ε c hε hc e) z v w
  change inner ε c hε hc e φ hφ hold hnew z v w =
    FlatCapFullFermiMetric.tensor φ c (regionMap ε c hε hc e z).val
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (regionMap ε c hε hc e) z v)
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (regionMap ε c hε hc e) z w) at hh
  rw [regionMap_val ε c hε hc e heU hz,regionMap_deriv ε c hε hc e heU he hz] at hh
  exact hh

include heU he in
/-- Smoothness, positivity and the bounded unit ball hold on the actual
attached chart image, not only on the coordinate strip. -/
theorem properties :
    ContMDiffOn 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) z
        (inner ε c hε hc e φ hφ hold hnew z)) e.target ∧
    ∀ z ∈ e.target,
      (∀ v w, inner ε c hε hc e φ hφ hold hnew z v w = inner ε c hε hc e φ hφ hold hnew z w v) ∧
      (∀ v, v ≠ 0 → 0 < inner ε c hε hc e φ hφ hold hnew z v v) ∧
      Bornology.IsVonNBounded ℝ
        {v : TangentSpace 𝓘(ℝ,Plane) z | inner ε c hε hc e φ hφ hold hnew z v v < 1} := by
  letI := regionChartedSpace (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  letI := regionIsManifold (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc)
  let g := FlatCapFullFermiMetric.metric φ ε c hε hc hφ hold hnew
  have ht := (sourceChart_target ε c hε hc e heU).symm
  have hs := OpenRegionMetricCharts.restriction_smooth (FlatCapFullFermiMetric.strip ε c) (FlatCapFullFermiMetric.strip_open ε c) (region_nonempty ε c hε hc) e.source e.open_source
  refine ⟨?_,?_⟩
  · exact MaximalChartMetricTransfer.localInner_smooth 𝓘(ℝ,Plane)
      (sourceChart ε c hε hc e) e.symm ht he hs.2 g
  · intro z hz
    exact ⟨TransferredOriginalMetric.localInner_symm 𝓘(ℝ,Plane)
        (sourceChart ε c hε hc e) e.symm g z,
      MaximalChartMetricTransfer.localInner_pos 𝓘(ℝ,Plane)
        (sourceChart ε c hε hc e) e.symm ht he hs.1 hs.2 g hz,
      MaximalChartMetricTransfer.localInner_bounded 𝓘(ℝ,Plane)
        (sourceChart ε c hε hc e) e.symm ht he hs.1 hs.2 g hz⟩
end SteklovLean.TransferredSeamMetric

/-- info: 'SteklovLean.TransferredSeamMetric.inner_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredSeamMetric.inner_apply
/-- info: 'SteklovLean.TransferredSeamMetric.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredSeamMetric.properties
