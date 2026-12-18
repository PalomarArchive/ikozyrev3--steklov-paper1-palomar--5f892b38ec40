module

public import SteklovLean.FraserSargentEndChartInverse
public import SteklovLean.FraserSargentMetricDecay

@[expose] public section

/-! # The actual induced intrinsic regular end of Fraser–Sargent -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentIntrinsicEnd
open FraserSargentEndChart FraserSargentEndChartInverse FraserSargentProperEmbedding
open FraserSargentHalfCylinderCharts FraserSargentLocalThickening FraserSargentPunctureParametrization
open HigherCodimensionImmersionPullbackMetric HigherCodimensionImmersionInducedMetric

/-- Smooth induced metric of the actual immersion, with unchanged tensor. -/
def metric (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :=
  smoothPullbackContMDiffRiemannianMetric (exteriorC2Immersion k l s T hk hl hs)
    (exteriorPosition_contMDiff k l s T)

/-- The true ambient differential factors through the true puncture-chart
differential and the ordinary puncture-position differential. -/
theorem ambientDifferential_eq_puncture (k l : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀)
    (q : HalfCylinder T) (hq : q ∈ tail T t₀) (v : TangentSpace (𝓡∂ 2) q) :
    ambientDifferential (exteriorC2Immersion k l s T hk hl hs) q v =
      fderiv ℝ (puncturePosition k l s) (chart T t₀ hT q)
        (mvfderiv (𝓡∂ 2) (chart T t₀ hT) q v) := by
  let P := chart T t₀ hT
  have hqs : q ∈ P.source := by simpa only [P, chart_source] using hq
  have hp := (chart_smooth T t₀ hT).contMDiffAt (P.open_source.mem_nhds hqs)
  have hz : P q ≠ 0 := by
    rw [chart_apply T t₀ hT q hq]
    exact HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero _ _
  have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, FraserSargentParametrization.Ambient) ∞
      (puncturePosition k l s) (P q) :=
    (puncturePosition_contDiffAt k l s (P q) hz).contMDiffAt
  have heq : exteriorPosition k l s T =ᶠ[𝓝 q] (puncturePosition k l s ∘ P) := by
    filter_upwards [(tail_isOpen T t₀).mem_nhds hq] with r hr
    exact exteriorPosition_eq_puncturePosition k l s T t₀ hT r hr
  have hd : mfderiv (𝓡∂ 2) 𝓘(ℝ, FraserSargentParametrization.Ambient)
      (exteriorPosition k l s T) q =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, FraserSargentParametrization.Ambient)
        (puncturePosition k l s ∘ P) q := heq.mfderiv_eq
  rw [mfderiv_comp q (hg.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd v

/-- The puncture coefficient is the actual manifold tensor metric. -/
theorem metric_conformal (k l : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀)
    (q : HalfCylinder T) (hq : q ∈ tail T t₀) (v w : TangentSpace (𝓡∂ 2) q) :
    (metric k l s T hk hl hs).inner q v w = punctureFactor k l s (chart T t₀ hT q) *
      inner ℝ (mvfderiv (𝓡∂ 2) (chart T t₀ hT) q v)
        (mvfderiv (𝓡∂ 2) (chart T t₀ hT) q w) := by
  change pullbackInner (exteriorC2Immersion k l s T hk hl hs) q v w = _
  rw [pullbackInner_apply, ambientDifferential_eq_puncture k l s T t₀ hk hl hs hT q hq v,
    ambientDifferential_eq_puncture k l s T t₀ hk hl hs hT q hq w]
  apply FraserSargentPunctureMetric.inner_fderiv_puncturePosition
  rw [chart_apply T t₀ hT q hq]
  exact HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero _ _

/-- All geometric and all-order analytic regular-end fields are derived
for the actual induced smooth metric and the literal open tail. -/
def data (k l : ℕ) (s T t₀ : ℝ) (hkl : l < k) (hl : 0 < l)
    (hs : s ≠ 0) (hT : T ≤ t₀) (ht₀ : 0 ≤ t₀) :
    IntrinsicRegularEndDefinition.Data
      (metric k l s T (hl.trans hkl).ne' hl.ne' hs) (tail T t₀) where
  multiplicity := k
  multiplicity_pos := hl.trans hkl
  t₀ := t₀
  chart := chart T t₀ hT
  chart_source := chart_source T t₀ hT
  chart_target := chart_target T t₀ hT
  chart_smooth := chart_smooth T t₀ hT
  chart_symm_smooth := chart_symm_smooth T t₀ hT
  atInfinity := chart_atInfinity T t₀ hT
  punctureFactor := punctureFactor k l s
  punctureFactor_pos := by
    intro z hz
    rw [chart_target] at hz
    exact punctureFactor_pos k l s (hl.trans hkl) hl hs z hz.2
  punctureFactor_smooth := by
    intro z hz
    rw [chart_target] at hz
    exact (punctureFactor_contDiffAt k l s z hz.2).contDiffWithinAt
  metric_conformal := metric_conformal k l s T t₀ (hl.trans hkl).ne' hl.ne' hs hT
  leadingConstant := (s*(k : ℝ)*(l : ℝ))^2/4
  leadingConstant_pos := (FraserSargentMetricDecay.metric_normal_form_with_decay
    (k : ℝ) (l : ℝ) s t₀ (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl) hs ht₀).1
  decayRate := 2*((k : ℝ)-(l : ℝ))
  relativeError := fun t _ => FraserSargentParametrization.metricRelativeError (k : ℝ) (l : ℝ) t
  factor_asymptotic := by
    intro t _ θ
    rw [cylinderMetricFactor_punctureFactor]
    exact FraserSargentParametrization.metricFactor_exponential (k : ℝ) (l : ℝ) s t
  relativeError_decay := FraserSargentMetricDecay.derivativeControlledExponentialDecay
    (k : ℝ) (l : ℝ) t₀ (Nat.cast_lt.mpr hkl) (Nat.cast_nonneg l) ht₀

/-- The actual tail is an intrinsic regular end of multiplicity k. -/
theorem isIntrinsicRegularEndOfMultiplicity (k l : ℕ) (s T t₀ : ℝ)
    (hkl : l < k) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) (ht₀ : 0 ≤ t₀) :
    IntrinsicRegularEndDefinition.IsIntrinsicRegularEndOfMultiplicity
      (metric k l s T (hl.trans hkl).ne' hl.ne' hs) (tail T t₀) k :=
  ⟨data k l s T t₀ hkl hl hs hT ht₀, rfl⟩

/-- The article's boundary root constructs the actual free-boundary
minimal immersion and its actual induced regular end together. -/
theorem exists_normalized_geometry (k l : ℕ) (hkl : l < k) (hl : 0 < l) :
    ∃ T : ℝ, 0 < T ∧
      (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ) ∧
      let s := FraserSargentParametrization.boundaryScale (k : ℝ) (l : ℝ) T
      let hs : s ≠ 0 := (FraserSargentParametrization.boundaryScale_pos
        (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
      HigherCodimensionStandardExteriorFBMS.ExteriorFBMS
        (exteriorC2Immersion k l s T (hl.trans hkl).ne' hl.ne' hs) ∧
      IntrinsicRegularEndDefinition.IsIntrinsicRegularEndOfMultiplicity
        (metric k l s T (hl.trans hkl).ne' hl.ne' hs) (tail T T) k := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ :=
    FraserSargentBoundaryRoot.existsUnique_positive_boundary_root (k : ℝ) (l : ℝ)
      (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl)
  refine ⟨T, hT, hroot,
    FraserSargentMinimality.normalizedExteriorFBMS k l T (hl.trans hkl) hl hT hroot, ?_⟩
  exact isIntrinsicRegularEndOfMultiplicity k l _ T T hkl hl _ le_rfl hT.le

end SteklovLean.FraserSargentIntrinsicEnd

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.metric

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.ambientDifferential_eq_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.ambientDifferential_eq_puncture

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.metric_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.metric_conformal

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.data

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.isIntrinsicRegularEndOfMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.isIntrinsicRegularEndOfMultiplicity

/-- info: 'SteklovLean.FraserSargentIntrinsicEnd.exists_normalized_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentIntrinsicEnd.exists_normalized_geometry
