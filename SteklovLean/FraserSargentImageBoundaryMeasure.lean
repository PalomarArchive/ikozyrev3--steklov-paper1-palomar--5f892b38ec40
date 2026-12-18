module

public import SteklovLean.FraserSargentImageManifold
public import SteklovLean.FraserSargentBoundaryL2Equiv

@[expose] public section

/-! # Physical boundary length on the literal embedded image

The image measure is the canonical length of the inclusion-induced metric.
Its equality with transported cylinder length is proved from genuine chart
parameters and speeds and uniqueness, rather than used as an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory Manifold Function
open scoped Manifold ContDiff Topology ENNReal
namespace SteklovLean.FraserSargentImageBoundaryMeasure
open FraserSargentImageManifold FraserSargentHalfCylinderCharts
open FraserSargentProperEmbedding FraserSargentBoundaryLengthDensity
open FinitePunctureConformalHarmonicity (metricAtOne)
open HigherCodimensionImmersionPullbackMetric

variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]

local notation "h" => homeomorph k l s T
local notation "g" => metricAtOne (metric k l s T)
local notation "g₀" => metricAtOne (FraserSargentIntrinsicEnd.metric k l s T
  (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out)
local notation "μ₀" => FraserSargentPhysicalBoundaryL2.boundaryMeasure k l s T
  (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out

/-- The canonical measure uses the actual image inclusion's metric. -/
def boundaryMeasure : Measure (Surface k l s T) :=
  ConformalBoundaryMeasure.measure g (isCompact_boundary k l s T)

instance boundaryMeasure_finite : IsFiniteMeasure (boundaryMeasure k l s T) :=
  ConformalBoundaryMeasure.measure_finite _ _

theorem parameters_eq (z : Model2) (c : Surface k l s T) :
    ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z c =
      ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z ((h).symm c) := by
  unfold ConformalBoundaryChartMeasure.parameters
  simp [extChartAt, SmoothHomeomorphTransport.chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph]

/-- Equality holds for the actual total inverse-chart functions. -/
theorem point_eq (z : Model2) (c : Surface k l s T) (t : ℝ) :
    ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c t =
      h (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z ((h).symm c) t) := by
  unfold ConformalBoundaryChartMeasure.point
  simpa only [(h).apply_symm_apply] using
    SmoothHomeomorphTransport.extChartAt_symm_apply h (𝓡∂ 2) ((h).symm c) _

theorem metricAtOne_eq_pullback :
    g = pullbackContMDiffRiemannianMetric (inclusionC2Immersion k l s T) := rfl

/-- True boundary speed computed from the literal ambient inclusion curve. -/
theorem density_eq (z : Model2) (c : Surface k l s T)
    (hz : z ∈ frontier (range (𝓡∂ 2))) {t : ℝ}
    (ht : t ∈ ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z c) :
    ConformalBoundaryChartMeasure.density (𝓡∂ 2) idEquiv g z c t =
      Real.sqrt (FraserSargentParametrization.metricFactor k l s T) := by
  rw [metricAtOne_eq_pullback, frame_density_eq_norm_deriv (𝓡∂ 2)
    ConformalDirichletModelTransport.trans_refl_eq.symm _ z c hz ht]
  have he : (fun u => (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c u :
      Surface k l s T).val) =
      fun u => exteriorPosition k l s T
        (ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z ((h).symm c) u) := by
    funext u
    rw [point_eq, homeomorph_apply]
  change ‖deriv (fun u => (ConformalBoundaryChartMeasure.point (𝓡∂ 2)
    idEquiv z c u : Surface k l s T).val) t‖ = _
  rw [he]
  have hz0 : z 0 = 0 := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hz
    exact hz.symm
  rw [(hasDerivAt_position_point k l s T z ((h).symm c) hz0 t).deriv]
  have hn := FraserSargentParametrization.angle_squared_norm (k : ℝ) (l : ℝ) s T (z 1+t)
  rw [real_inner_self_eq_norm_sq] at hn
  rw [← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Each physical chart measure is the exact pushforward of its source
chart measure, with the common genuine parameter domain and length density. -/
theorem chartMeasure_eq_map (z : Model2) (c : Surface k l s T)
    (hz : z ∈ frontier (range (𝓡∂ 2))) :
    ConformalBoundaryChartMeasure.chartMeasure (𝓡∂ 2) idEquiv g z c =
      Measure.map h (ConformalBoundaryChartMeasure.chartMeasure (𝓡∂ 2) idEquiv g₀ z ((h).symm c)) := by
  have hd : (fun t => ENNReal.ofReal
      (ConformalBoundaryChartMeasure.density (𝓡∂ 2) idEquiv g z c t)) =ᵐ[
      volume.restrict (ConformalBoundaryChartMeasure.parameters (𝓡∂ 2) idEquiv z ((h).symm c))]
      (fun t => ENNReal.ofReal
        (ConformalBoundaryChartMeasure.density (𝓡∂ 2) idEquiv g₀ z ((h).symm c) t)) := by
    filter_upwards [ae_restrict_mem (ConformalBoundaryChartMeasure.isOpen_parameters
      (𝓡∂ 2) idEquiv ConformalDirichletModelTransport.trans_refl_eq.symm z ((h).symm c) hz).measurableSet]
      with t ht
    rw [density_eq k l s T z c hz (by rwa [parameters_eq]),
      FraserSargentBoundaryLengthDensity.density_eq k l s T
        (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out z ((h).symm c) hz ht]
  unfold ConformalBoundaryChartMeasure.chartMeasure
  rw [parameters_eq, withDensity_congr_ae hd]
  have hp : ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z c =
      h ∘ ConformalBoundaryChartMeasure.point (𝓡∂ 2) idEquiv z ((h).symm c) :=
    funext (point_eq k l s T z c)
  rw [hp]
  exact ((h).continuous.measurable.aemeasurable.map_map_of_aemeasurable
    (ConformalBoundaryChartMeasure.aemeasurable_point_length (𝓡∂ 2) idEquiv
      ConformalDirichletModelTransport.trans_refl_eq.symm g₀ z ((h).symm c) hz)).symm

/-- Exact identification of the canonical measures, derived by uniqueness
from their physical boundary support and all true chart readings. -/
theorem boundaryMeasure_eq_map : boundaryMeasure k l s T = Measure.map h μ₀ := by
  unfold boundaryMeasure ConformalBoundaryMeasure.measure
  apply ConformalBoundaryChartMeasure.measureOf_eq_of_chart_readings (𝓡∂ 2) idEquiv
    ConformalDirichletModelTransport.trans_refl_eq.symm
  · rw [Measure.restrict_map (h).continuous.measurable (isCompact_boundary k l s T).measurableSet]
    have hb : h ⁻¹' (𝓡∂ 2).boundary (Surface k l s T) =
        (𝓡∂ 2).boundary (HalfCylinder T) := by
      rw [boundary_eq_image, (h).injective.preimage_image]
    rw [hb]
    congr 1
    exact ConformalBoundaryMeasure.measureOf_restrict_boundary (𝓡∂ 2) idEquiv
      ConformalDirichletModelTransport.trans_refl_eq.symm g₀
      (FraserSargentPhysicalBoundaryL2.isCompact_boundary T)
  · intro c z hz
    rw [Measure.restrict_map (h).continuous.measurable
      (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet]
    have hs : h ⁻¹' (chartAt (EuclideanHalfSpace 2) c).source =
        (chartAt (EuclideanHalfSpace 2) ((h).symm c)).source := by
      ext q
      change (h).symm (h q) ∈ (chartAt (EuclideanHalfSpace 2) ((h).symm c)).source ↔
        q ∈ (chartAt (EuclideanHalfSpace 2) ((h).symm c)).source
      rw [(h).symm_apply_apply]
    rw [hs, chartMeasure_eq_map k l s T z c hz]
    congr 1
    exact ConformalBoundaryChartMeasure.measureOf_restrict_chart (𝓡∂ 2) idEquiv
      ConformalDirichletModelTransport.trans_refl_eq.symm g₀
      (FraserSargentPhysicalBoundaryL2.isCompact_boundary T) z ((h).symm c) hz

/-- The actual surface diffeomorphism preserves the two canonical lengths. -/
theorem homeomorph_measurePreserving :
    MeasurePreserving h μ₀ (boundaryMeasure k l s T) :=
  ⟨(h).continuous.measurable, (boundaryMeasure_eq_map k l s T).symm⟩

/-- Its true global inverse also preserves physical length. -/
theorem inverse_measurePreserving :
    MeasurePreserving (h).symm (boundaryMeasure k l s T) μ₀ := by
  refine ⟨(h).symm.continuous.measurable, ?_⟩
  rw [boundaryMeasure_eq_map, Measure.map_map (h).symm.continuous.measurable
    (h).continuous.measurable]
  have hi : (h).symm ∘ h = id := funext (h).symm_apply_apply
  rw [hi, Measure.map_id]

/-- The literal image's physical initial circle, retaining the quotient angle. -/
def boundaryInclusion : AddCircle (2*Real.pi) → Surface k l s T :=
  h ∘ FraserSargentPhysicalBoundaryL2.boundaryInclusion T

theorem boundaryInclusion_continuous : Continuous (boundaryInclusion k l s T) :=
  (h).continuous.comp (FraserSargentPhysicalBoundaryL2.boundaryInclusion_continuous T)

/-- The derived image length is the exact speed-scaled circle volume. -/
theorem boundaryMeasure_eq_circle : boundaryMeasure k l s T =
    ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) •
      Measure.map (boundaryInclusion k l s T) (volume : Measure (AddCircle (2*Real.pi))) := by
  rw [boundaryMeasure_eq_map, FraserSargentBoundaryMeasureTransport.boundaryMeasure_eq,
    Measure.map_smul _ (h).continuous.measurable.aemeasurable,
    Measure.map_map (h).continuous.measurable
      (FraserSargentPhysicalBoundaryL2.boundaryInclusion_continuous T).measurable]
  rfl

theorem boundaryInclusion_measurePreserving :
    MeasurePreserving (boundaryInclusion k l s T)
      (FraserSargentBoundaryL2Equiv.circleMeasure k l s T) (boundaryMeasure k l s T) :=
  (homeomorph_measurePreserving k l s T).comp
    (FraserSargentBoundaryMeasureTransport.boundaryInclusion_measurePreserving k l s T
      (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out)

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An onto physical L2 isometry, equally over real and complex scalars. -/
def equiv : Lp E 2 (boundaryMeasure k l s T) ≃ₗᵢ[𝕜] Lp E 2 μ₀ :=
  L2MeasurableEmbeddingEquiv.equiv (h).measurableEmbedding
    (homeomorph_measurePreserving k l s T)

/-- Forward pullback is literal composition with the true surface map. -/
theorem equiv_ae (u : Lp E 2 (boundaryMeasure k l s T)) :
    (equiv (𝕜 := 𝕜) k l s T u : HalfCylinder T → E) =ᵐ[μ₀]
      (u : Surface k l s T → E) ∘ h :=
  L2MeasurableEmbeddingEquiv.equiv_ae _ _ u

/-- The inverse acts by composition with the actual global inverse map. -/
theorem equiv_symm_ae (v : Lp E 2 μ₀) :
    ((equiv (𝕜 := 𝕜) k l s T).symm v : Surface k l s T → E) =ᵐ[boundaryMeasure k l s T]
      (v : HalfCylinder T → E) ∘ (h).symm := by
  let u := Lp.compMeasurePreserving (h).symm (inverse_measurePreserving k l s T) v
  have hu : equiv (𝕜 := 𝕜) k l s T u = v := by
    apply Lp.ext
    have he := (homeomorph_measurePreserving k l s T).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving v (inverse_measurePreserving k l s T))
    exact (equiv_ae k l s T u).trans (by simpa only [Function.comp_def,
      (h).symm_apply_apply] using he)
  have he : (equiv (𝕜 := 𝕜) k l s T).symm v = u := by
    rw [← hu, LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  exact Lp.coeFn_compMeasurePreserving v (inverse_measurePreserving k l s T)

/-- The actual image measure and source measure have precisely matching L2 classes. -/
theorem memLp_iff {f : Surface k l s T → E} :
    MemLp f 2 (boundaryMeasure k l s T) ↔ MemLp (f ∘ h) 2 μ₀ := by
  rw [boundaryMeasure_eq_map]
  exact (h).measurableEmbedding.memLp_map_measure_iff

/-- Exact action on a specified representative, not just an abstract isometry. -/
theorem equiv_toLp {f : Surface k l s T → E}
    (hf : MemLp f 2 (boundaryMeasure k l s T)) :
    equiv (𝕜 := 𝕜) k l s T (hf.toLp f) =
      (hf.comp_measurePreserving (homeomorph_measurePreserving k l s T)).toLp (f ∘ h) :=
  Lp.toLp_compMeasurePreserving hf (homeomorph_measurePreserving k l s T)

/-- Literal ambient coordinate traces belong to native image boundary L2. -/
theorem coordinate_memLp (i : Fin 4) :
    MemLp (fun y : Surface k l s T => WithLp.ofLp y.val i) 2 (boundaryMeasure k l s T) := by
  apply (memLp_iff k l s T).mpr
  exact FraserSargentPhysicalBoundaryL2.coordinate_memLp k l s T
    (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out i

/-- The actual inclusion coordinate, viewed in its original physical L2. -/
def coordinateL2 (i : Fin 4) : Lp ℝ 2 (boundaryMeasure k l s T) :=
  (coordinate_memLp k l s T i).toLp (fun y : Surface k l s T => WithLp.ofLp y.val i)

/-- The exact physical coordinate classes agree under the constructed isometry. -/
theorem equiv_coordinateL2 (i : Fin 4) :
    equiv (𝕜 := ℝ) k l s T (coordinateL2 k l s T i) =
      FraserSargentPhysicalBoundaryL2.coordinateL2 k l s T
        (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out i := by
  rw [coordinateL2, equiv_toLp]
  rfl

end SteklovLean.FraserSargentImageBoundaryMeasure

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_finite

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.parameters_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.parameters_eq

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.point_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.point_eq

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.metricAtOne_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.metricAtOne_eq_pullback

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.density_eq

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.chartMeasure_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.chartMeasure_eq_map

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_eq_map

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.homeomorph_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.homeomorph_measurePreserving

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.inverse_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.inverse_measurePreserving

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion_continuous

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryMeasure_eq_circle

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.boundaryInclusion_measurePreserving

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.equiv

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.equiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.equiv_ae

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.equiv_symm_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.equiv_symm_ae

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.memLp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.memLp_iff

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.equiv_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.equiv_toLp

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.coordinate_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.coordinate_memLp

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.coordinateL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.coordinateL2

/-- info: 'SteklovLean.FraserSargentImageBoundaryMeasure.equiv_coordinateL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageBoundaryMeasure.equiv_coordinateL2
