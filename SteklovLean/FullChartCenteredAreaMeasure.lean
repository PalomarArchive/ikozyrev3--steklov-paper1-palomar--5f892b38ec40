module

public import SteklovLean.AffineHaarIntegration
public import SteklovLean.FullChartHaarNormalization
public import SteklovLean.ImmersionChartFlux
public import SteklovLean.WeakCotangentRiemannian

@[expose] public section

/-! # The actual Riemannian area measure in centered boundary coordinates
The original chart density and the exact affine Haar transport identify the
old Riemannian measure with the pushforward of the actual induced area.
The factor remains explicit for arbitrary Haar data and disappears for the
original basis Haar measure. No new physical measure is substituted.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCenteredAreaMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open WeakCotangentRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The literal image of the old full chart target under the old affine map. -/
def planeTarget : Set CoordinatePlane := T '' (extChartAt I c).target

/-- The existing globally measurable inverse-chart representative, in the
old centered coordinates. It is the true inverse on the actual target. -/
def point : CoordinatePlane → M := chartPull I c ∘ (T).symm

theorem measurableSet_planeTarget : MeasurableSet (planeTarget e z c) :=
  (T).measurableEmbedding.measurableSet_image.mpr (measurableSet_extChartAt_target c)

theorem measurable_point : Measurable (point e z c) := by
  have hc : Measurable (chartPull I c) := measurable_chartPull c
  exact hc.comp (T).symm.continuous.measurable

theorem inverse_mem_target {y : CoordinatePlane} (hy : y ∈ planeTarget e z c) :
    (T).symm y ∈ (extChartAt I c).target := by
  obtain ⟨v, hv, rfl⟩ := hy
  simpa only [Homeomorph.symm_apply_apply] using hv

/-- In the genuine coordinate domain, point reads the original physical point. -/
theorem point_eq_inverse {y : CoordinatePlane} (hy : y ∈ planeTarget e z c) :
    point e z c y = (extChartAt I c).symm ((T).symm y) :=
  chartPull_eqOn c (inverse_mem_target e z c hy)

/-- The genuine induced area density on the literal centered chart domain. -/
def areaMeasure : Measure CoordinatePlane :=
  (volume.restrict (planeTarget e z c)).withDensity
    (fun y ↦ ENNReal.ofReal (area F b c (point e z c y)))

/-- The original Riemannian chart density is precisely the actual area here. -/
theorem density_eq_area {y : CoordinatePlane} (hy : y ∈ planeTarget e z c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    riemannianChartDensity I b c ((T).symm y) =
      ENNReal.ofReal (area F b c (point e z c y)) := by
  intro g instMetric
  rw [point_eq_inverse e z c hy]
  exact riemannianChartDensity_eq F b c (inverse_mem_target e z c hy)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The old density-weighted chart measure has this exact centered image. -/
theorem map_weighted_chart :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map T ((μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target) =
      haarFactor μ volume (coordinateFrame e) • areaMeasure e z c F := by
  intro g instMetric instContinuous
  rw [AffineHaarIntegration.map_withDensity_restrict μ volume (coordinateFrame e)
    (-coordinateFrame e z) (measurable_riemannianChartDensity I b c)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e z c)] with y hy
  exact density_eq_area e z c F hy

/-- Restriction of the original Riemannian measure is the actual physical
pushforward, with the Haar normalization retained explicitly. -/
theorem riemannianMeasure_restrict_eq_map :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (Pointwise.riemannianMeasure I μ b).restrict (chartAt (EuclideanHalfSpace 2) c).source =
      haarFactor μ volume (coordinateFrame e) • Measure.map (point e z c) (areaMeasure e z c F) := by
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
  have ht : Measure.map (point e z c) (Measure.map T ν) = Measure.map (chartPull I c) ν := by
    rw [Measure.map_map (measurable_point e z c) (T).continuous.measurable]
    congr 1
    funext v
    simp only [point, comp_apply, Homeomorph.symm_apply_apply]
  change (SteklovLean.riemannianMeasure I μ b).restrict _ = _
  rw [hm, he, ← ht, map_weighted_chart e z c F μ, Measure.map_smul _ (measurable_point e z c).aemeasurable]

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
      Measure.map (point e z c) (areaMeasure e z c F) := by
  intro g instMetric instContinuous
  simpa only [FullChartHaarNormalization.haarFactor_basisHaar, one_smul] using
    riemannianMeasure_restrict_eq_map e z c F (halfSpaceBasis e).addHaar

end SteklovLean.FullChartCenteredAreaMeasure

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.planeTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.planeTarget

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.point

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.measurableSet_planeTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.measurableSet_planeTarget

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.measurable_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.measurable_point

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.inverse_mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.inverse_mem_target

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.point_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.point_eq_inverse

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.areaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.areaMeasure

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.density_eq_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.density_eq_area

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.map_weighted_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.map_weighted_chart

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.riemannianMeasure_restrict_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.riemannianMeasure_restrict_eq_map

/-- info: 'SteklovLean.FullChartCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict
