module

public import SteklovLean.RiemannianChartArea
public import SteklovLean.PairChartAreaMeasure

@[expose] public section

/-! # Exact pair-coordinate reading of arbitrary intrinsic Riemannian volume
The old physical chart and its measurable inverse are kept unchanged.
The intrinsic Gram density supplies the actual volume in those coordinates.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianPairChartMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open WeakCotangentRiemannian HalfSpaceBoundaryPrimitive RiemannianChartArea
open PairChartAreaMeasure (planeTarget point measurableSet_planeTarget measurable_point
  inverse_mem_target point_eq_inverse point_eq_fromPair chart_point continuousOn_point)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (ContinuousLinearEquiv.symm (fromPair e)) (0 : ℝ × ℝ)

/-- The intrinsic area density on the literal pair chart domain. -/
def areaMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (planeTarget e c)).withDensity
    (fun y ↦ ENNReal.ofReal (area I b c (point e c y)))

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The existing Riemannian chart density is precisely the actual area here. -/
theorem density_eq_area {y : (ℝ × ℝ)} (hy : y ∈ planeTarget e c) :
    riemannianChartDensity I b c ((T).symm y) =
      ENNReal.ofReal (area I b c (point e c y)) := by
  rw [point_eq_inverse e c hy]
  exact chartDensity_eq I b c (inverse_mem_target e c hy)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The old density-weighted chart measure has this exact pair-coordinate image. -/
theorem map_weighted_chart :
    Measure.map T ((μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target) =
      haarFactor μ volume (fromPair e).symm • areaMeasure e c := by
  rw [AffineHaarIntegration.map_withDensity_restrict μ volume (fromPair e).symm
    (0 : ℝ × ℝ) (measurable_riemannianChartDensity I b c)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e c)] with y hy
  exact density_eq_area e c hy

/-- Restriction of the original Riemannian measure is the actual physical
pushforward, with the Haar normalization retained explicitly. -/
theorem riemannianMeasure_restrict_eq_map :
    (Pointwise.riemannianMeasure I μ b).restrict (chartAt (EuclideanHalfSpace 2) c).source =
      haarFactor μ volume (fromPair e).symm • Measure.map (point e c) (areaMeasure e c) := by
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
  rw [hm, he, ← ht, map_weighted_chart e c μ, Measure.map_smul _ (measurable_point e c).aemeasurable]

omit μ [μ.IsAddHaarMeasure] in
/-- The canonical original basis Haar measure gives the correctly normalized
physical area, with no residual scalar in the measure equality. -/
theorem riemannianMeasure_basisHaar_restrict :
    (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source =
      Measure.map (point e c) (areaMeasure e c) := by
  simpa only [PairChartHaarNormalization.haarFactor_basisHaar, one_smul] using
    riemannianMeasure_restrict_eq_map e c (halfSpaceBasis e).addHaar

/-- A compact portion of the pair target corresponds to precisely that
physical region, under the original globally defined Riemannian measure. -/
theorem riemannianMeasure_basisHaar_compact {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKT : K ⊆ planeTarget e c) :
    (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict (point e c '' K) =
      Measure.map (point e c) ((volume.restrict K).withDensity
        (fun y ↦ ENNReal.ofReal (area I b c (point e c y)))) := by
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
    riemannianMeasure_basisHaar_restrict e c,
    Measure.restrict_map (measurable_point e c) himage.measurableSet]
  congr 1
  rw [areaMeasure, restrict_withDensity',
    Measure.restrict_restrict ((measurable_point e c) himage.measurableSet), hinter]

end SteklovLean.RiemannianPairChartMeasure

/-- info: 'SteklovLean.RiemannianPairChartMeasure.riemannianMeasure_restrict_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairChartMeasure.riemannianMeasure_restrict_eq_map

/-- info: 'SteklovLean.RiemannianPairChartMeasure.riemannianMeasure_basisHaar_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairChartMeasure.riemannianMeasure_basisHaar_compact
