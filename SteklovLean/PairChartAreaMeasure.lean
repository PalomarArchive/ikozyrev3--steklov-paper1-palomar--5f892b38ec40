module

public import SteklovLean.AffineHaarIntegration
public import SteklovLean.PairChartHaarNormalization
public import SteklovLean.ImmersionChartFlux
public import SteklovLean.WeakCotangentRiemannian

@[expose] public section

/-! # The original Riemannian area in actual pair coordinates
The pair chart used by boundary Poincare transports the original measure
with the derived Haar factor. Canonical basis Haar gives factor exactly one.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.PairChartAreaMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open WeakCotangentRiemannian HalfSpaceBoundaryPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (ContinuousLinearEquiv.symm (fromPair e)) (0 : ℝ × ℝ)

/-- The literal image of the old full chart target under the old affine map. -/
def planeTarget : Set (ℝ × ℝ) := T '' (extChartAt I c).target

/-- The existing globally measurable inverse-chart representative, in the
original pair coordinates. It is the true inverse on the actual target. -/
def point : (ℝ × ℝ) → M := chartPull I c ∘ (T).symm

theorem measurableSet_planeTarget : MeasurableSet (planeTarget e c) :=
  (T).measurableEmbedding.measurableSet_image.mpr (measurableSet_extChartAt_target c)

theorem measurable_point : Measurable (point e c) := by
  have hc : Measurable (chartPull I c) := measurable_chartPull c
  exact hc.comp (T).symm.continuous.measurable

theorem inverse_mem_target {y : (ℝ × ℝ)} (hy : y ∈ planeTarget e c) :
    (T).symm y ∈ (extChartAt I c).target := by
  obtain ⟨v, hv, rfl⟩ := hy
  simpa only [Homeomorph.symm_apply_apply] using hv

/-- In the genuine coordinate domain, point reads the original physical point. -/
theorem point_eq_inverse {y : (ℝ × ℝ)} (hy : y ∈ planeTarget e c) :
    point e c y = (extChartAt I c).symm ((T).symm y) :=
  chartPull_eqOn c (inverse_mem_target e c hy)

/-- The genuine induced area density on the literal pair chart domain. -/
def areaMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (planeTarget e c)).withDensity
    (fun y ↦ ENNReal.ofReal (area F b c (point e c y)))

/-- The original Riemannian chart density is precisely the actual area here. -/
theorem density_eq_area {y : (ℝ × ℝ)} (hy : y ∈ planeTarget e c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    riemannianChartDensity I b c ((T).symm y) =
      ENNReal.ofReal (area F b c (point e c y)) := by
  intro g instMetric
  rw [point_eq_inverse e c hy]
  exact riemannianChartDensity_eq F b c (inverse_mem_target e c hy)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The old density-weighted chart measure has this exact pair-coordinate image. -/
theorem map_weighted_chart :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map T ((μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target) =
      haarFactor μ volume (fromPair e).symm • areaMeasure e c F := by
  intro g instMetric instContinuous
  rw [AffineHaarIntegration.map_withDensity_restrict μ volume (fromPair e).symm
    (0 : ℝ × ℝ) (measurable_riemannianChartDensity I b c)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e c)] with y hy
  exact density_eq_area e c F hy

/-- Restriction of the original Riemannian measure is the actual physical
pushforward, with the Haar normalization retained explicitly. -/
theorem riemannianMeasure_restrict_eq_map :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (Pointwise.riemannianMeasure I μ b).restrict (chartAt (EuclideanHalfSpace 2) c).source =
      haarFactor μ volume (fromPair e).symm • Measure.map (point e c) (areaMeasure e c F) := by
  intro g instMetric instContinuous
  let ν := (μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target
  have hself : ((extChartAt I c).symm.trans (extChartAt I c)).target =
      (extChartAt I c).target := by
    rw [ext_coord_change_target_eq]
    exact inter_eq_left.mpr (fun _ hy ↦ (extChartAt I c).map_target hy)
  have hm := riemannianMeasure_restrict_overlap_eq_map I μ b c c
  rw [inter_self, hself] at hm
  have he : Measure.map (extChartAt I c).symm ν = Measure.map (chartPull I c) ν := by
    apply Measure.map_congr
    have htarget : MeasurableSet (extChartAt I c).target := measurableSet_extChartAt_target c
    filter_upwards [ae_restrict_mem htarget] with v hv
    exact (chartPull_eqOn c hv).symm
  have ht : Measure.map (point e c) (Measure.map T ν) = Measure.map (chartPull I c) ν := by
    rw [Measure.map_map (measurable_point e c) (T).continuous.measurable]
    congr 1
    funext v
    simp only [point, comp_apply, Homeomorph.symm_apply_apply]
  change (SteklovLean.riemannianMeasure I μ b).restrict _ = _
  rw [hm, he, ← ht, map_weighted_chart e c F μ, Measure.map_smul _ (measurable_point e c).aemeasurable]

omit μ [μ.IsAddHaarMeasure] in
/-- The canonical original basis Haar measure gives the correctly normalized
physical area, with no residual scalar in the measure equality. -/
theorem riemannianMeasure_basisHaar_restrict :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source =
      Measure.map (point e c) (areaMeasure e c F) := by
  intro g instMetric instContinuous
  simpa only [PairChartHaarNormalization.haarFactor_basisHaar, one_smul] using
    riemannianMeasure_restrict_eq_map e c F (halfSpaceBasis e).addHaar

/-- On the actual target this is exactly the inverse reading used in
BoundaryChartPhysicalPoincare, not a different representative. -/
theorem point_eq_fromPair {y : ℝ × ℝ} (hy : y ∈ planeTarget e c) :
    point e c y = (extChartAt I c).symm (fromPair e y) := by
  rw [point_eq_inverse e c hy]
  simp only [affine_symm_apply, sub_zero, ContinuousLinearEquiv.symm_symm]

/-- The true coordinate reading recovers every point of the pair target. -/
theorem chart_point {y : ℝ × ℝ} (hy : y ∈ planeTarget e c) :
    T (extChartAt I c (point e c y)) = y := by
  rw [point_eq_inverse e c hy, (extChartAt I c).right_inv (inverse_mem_target e c hy)]
  exact (T).apply_symm_apply y

/-- The measurable representative is continuous on the genuine chart target. -/
theorem continuousOn_point : ContinuousOn (point e c) (planeTarget e c) := by
  have h := (continuousOn_extChartAt_symm c).comp
    (T).symm.continuous.continuousOn (fun y hy ↦ inverse_mem_target e c hy)
  apply h.congr
  intro y hy
  exact point_eq_inverse e c hy

/-- A compact portion of the pair target corresponds to precisely that
physical region, under the original globally defined Riemannian measure. -/
theorem riemannianMeasure_basisHaar_compact {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKT : K ⊆ planeTarget e c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict (point e c '' K) =
      Measure.map (point e c) ((volume.restrict K).withDensity
        (fun y ↦ ENNReal.ofReal (area F b c (point e c y)))) := by
  intro g instMetric instContinuous
  have himage : IsCompact (point e c '' K) :=
    hK.image_of_continuousOn ((continuousOn_point e c).mono hKT)
  have hsource : point e c '' K ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro x ⟨y, hy, rfl⟩
    rw [point_eq_inverse e c (hKT hy)]
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (inverse_mem_target e c (hKT hy))
  have hinter : (point e c) ⁻¹' (point e c '' K) ∩ planeTarget e c = K := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hy⟩
      have hzy : z = y := by
        have h := congrArg (fun p ↦ T (extChartAt I c p)) heq
        rwa [chart_point e c (hKT hz), chart_point e c hy] at h
      rwa [← hzy]
    · intro hy
      exact ⟨mem_image_of_mem (point e c) hy, hKT hy⟩
  rw [← Measure.restrict_restrict_of_subset hsource,
    riemannianMeasure_basisHaar_restrict e c F,
    Measure.restrict_map (measurable_point e c) himage.measurableSet]
  congr 1
  rw [areaMeasure, restrict_withDensity',
    Measure.restrict_restrict ((measurable_point e c) himage.measurableSet), hinter]

end SteklovLean.PairChartAreaMeasure

/-- info: 'SteklovLean.PairChartAreaMeasure.planeTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.planeTarget

/-- info: 'SteklovLean.PairChartAreaMeasure.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.point

/-- info: 'SteklovLean.PairChartAreaMeasure.measurableSet_planeTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.measurableSet_planeTarget

/-- info: 'SteklovLean.PairChartAreaMeasure.measurable_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.measurable_point

/-- info: 'SteklovLean.PairChartAreaMeasure.inverse_mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.inverse_mem_target

/-- info: 'SteklovLean.PairChartAreaMeasure.point_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.point_eq_inverse

/-- info: 'SteklovLean.PairChartAreaMeasure.areaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.areaMeasure

/-- info: 'SteklovLean.PairChartAreaMeasure.density_eq_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.density_eq_area

/-- info: 'SteklovLean.PairChartAreaMeasure.map_weighted_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.map_weighted_chart

/-- info: 'SteklovLean.PairChartAreaMeasure.riemannianMeasure_restrict_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.riemannianMeasure_restrict_eq_map

/-- info: 'SteklovLean.PairChartAreaMeasure.riemannianMeasure_basisHaar_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.riemannianMeasure_basisHaar_restrict

/-- info: 'SteklovLean.PairChartAreaMeasure.point_eq_fromPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.point_eq_fromPair

/-- info: 'SteklovLean.PairChartAreaMeasure.chart_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.chart_point

/-- info: 'SteklovLean.PairChartAreaMeasure.continuousOn_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.continuousOn_point

/-- info: 'SteklovLean.PairChartAreaMeasure.riemannianMeasure_basisHaar_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartAreaMeasure.riemannianMeasure_basisHaar_compact
