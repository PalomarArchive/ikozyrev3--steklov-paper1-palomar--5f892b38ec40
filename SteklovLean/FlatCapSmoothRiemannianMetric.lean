module

public import SteklovLean.FlatCapMetricComparison
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-!
# A genuine smooth Riemannian metric on the full open cap

The full radius is `3+c`, not merely the flat central radius `c`.
The metric is the previously constructed Cartesian tensor, including its
angularly varying outer annulus. This gives the open disk its intrinsic
smooth geometry. Attaching its outer boundary to the original surface and
identifying the global area measure remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Bundle Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.FlatCapSmoothRiemannianMetric
open SteklovLean.FlatCapCartesianTensor
open SteklovLean.FlatCapFullWarping

/-- The entire open cap, including the variable outer annulus. -/
abbrev Disk (c : ℝ) := {x : Plane // ‖x‖ < outerRadius c}

public theorem diskOpen (c : ℝ) : IsOpen {x : Plane | ‖x‖ < outerRadius c} :=
  isOpen_lt continuous_norm continuous_const

public theorem diskNonempty (c : ℝ) (hc : 0 < c) : Nonempty (Disk c) := by
  refine ⟨⟨0, ?_⟩⟩
  simp [outerRadius]
  linarith

/-- The Cartesian chart on the entire open cap. -/
@[instance_reducible]
def diskChartedSpace (c : ℝ) (hc : 0 < c) : ChartedSpace Plane (Disk c) := by
  haveI : Nonempty {x : Plane // x ∈ {y : Plane | ‖y‖ < outerRadius c}} := diskNonempty c hc
  let h := (diskOpen c).isOpenEmbedding_subtypeVal
  exact (h.toOpenPartialHomeomorph Subtype.val).singletonChartedSpace
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source Subtype.val h)

/-- The full open cap has the ordinary smooth planar manifold structure. -/
theorem diskIsManifold (c : ℝ) (hc : 0 < c) :
    letI : ChartedSpace Plane (Disk c) := diskChartedSpace c hc
    IsManifold 𝓘(ℝ, Plane) ∞ (Disk c) := by
  letI : ChartedSpace Plane (Disk c) := diskChartedSpace c hc
  haveI : Nonempty {x : Plane // x ∈ {y : Plane | ‖y‖ < outerRadius c}} := diskNonempty c hc
  let h := (diskOpen c).isOpenEmbedding_subtypeVal
  exact (h.toOpenPartialHomeomorph Subtype.val).isManifold_singleton
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source Subtype.val h)

/-- The exact positive smooth Cartesian tensor defines a genuine Mathlib
`ContMDiffRiemannianMetric` on every point of the full open cap. -/
def capMetric (φ : ℝ × ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (hφpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ)) :
    letI : ChartedSpace Plane (Disk c) := diskChartedSpace c hc
    letI : IsManifold 𝓘(ℝ, Plane) ∞ (Disk c) := diskIsManifold c hc
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
      (fun p : Disk c => TangentSpace 𝓘(ℝ, Plane) p) := by
  letI : ChartedSpace Plane (Disk c) := diskChartedSpace c hc
  letI : IsManifold 𝓘(ℝ, Plane) ∞ (Disk c) := diskIsManifold c hc
  refine {
    inner := fun p => metricInner φ c p.1
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro p v w
    exact metricInner_symm φ c p.1 v w
  · intro p v hv
    exact metricInner_pos_on_cap hc hφpos p.property hv
  · intro p
    obtain ⟨m, M, hm, hM, hb⟩ :=
      SteklovLean.FlatCapMetricComparison.exists_uniform_closed_cap_bounds
        hc hφ hper hφpos
    change Bornology.IsVonNBounded ℝ
      {v : Plane | metricInner φ c p.1 v v < 1}
    apply NormedSpace.isVonNBounded_of_isBounded ℝ
    show Bornology.IsBounded {v : Plane | metricInner φ c p.1 v v < 1}
    have hbdd : Bornology.IsBounded
        (Metric.closedBall (0 : Plane) (max 1 (1 / m))) := Metric.isBounded_closedBall
    apply hbdd.subset
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlow := (hb p.1 p.property.le v).1
    rw [← norm_sq_eq_radiusSq] at hlow
    have hq : m * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt hlow hv
    have hsq : ‖v‖ ^ 2 < 1 / m := (lt_div_iff₀ hm).2 (by simpa [mul_comm] using hq)
    by_cases hvone : ‖v‖ ≤ 1
    · exact hvone.trans (le_max_left _ _)
    · have hone : 1 < ‖v‖ := lt_of_not_ge hvone
      have hnormsq : ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      exact hnormsq.trans (le_of_lt hsq) |>.trans (le_max_right _ _)
  · intro p0
    rw [Bundle.contMDiffAt_section]
    haveI : Nonempty {x : Plane // x ∈ {y : Plane | ‖y‖ < outerRadius c}} := diskNonempty c hc
    haveI : Nonempty {x : Plane // ‖x‖ < outerRadius c} := diskNonempty c hc
    let h := (diskOpen c).isOpenEmbedding_subtypeVal
    have hval : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (Subtype.val : Disk c → Plane) := contMDiff_isOpenEmbedding h
    have hmetric : ContMDiff 𝓘(ℝ, Plane)
        𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
        (fun p : Disk c => metricInner φ c p.1) :=
      (contDiff_metricInner φ c hc hφ hper).contMDiff.comp hval
    have hder (x : Disk c) :
        fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
          (x : Plane) = ContinuousLinearMap.id ℝ Plane := by
      have hx : (x : Plane) ∈ Set.range (Subtype.val : Disk c → Plane) := ⟨x, rfl⟩
      have hev :
          (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm) =ᶠ[𝓝 (x : Plane)]
            (id : Plane → Plane) := by
        filter_upwards [h.isOpen_range.mem_nhds hx] with y hy
        exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
          (f := (Subtype.val : Disk c → Plane)) h hy
      rw [hev.fderiv_eq]
      simp
    have heq :
        (fun x : Disk c =>
          (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
            (fun b : Disk c => TangentSpace 𝓘(ℝ, Plane) b →L[ℝ]
              TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ) p0
              ⟨x, metricInner φ c x.1⟩).2) =
        (fun x : Disk c => metricInner φ c x.1) := by
      funext x
      ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        TangentSpace]
      change metricValue φ c x.1
          ((fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
              (x : Plane)) v)
          ((fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
              (x : Plane)) w) = metricValue φ c x.1 v w
      rw [hder x]
      simp
    rw [heq]
    exact hmetric.contMDiffAt

end SteklovLean.FlatCapSmoothRiemannianMetric

/-- info: 'SteklovLean.FlatCapSmoothRiemannianMetric.diskIsManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapSmoothRiemannianMetric.diskIsManifold

/-- info: 'SteklovLean.FlatCapSmoothRiemannianMetric.capMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapSmoothRiemannianMetric.capMetric
