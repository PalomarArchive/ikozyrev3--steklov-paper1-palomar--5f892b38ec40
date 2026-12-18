module

public import SteklovLean.FullChartCenteredAreaMeasure
public import SteklovLean.RiemannianChartArea

@[expose] public section

/-! # Intrinsic Riemannian area in centered boundary coordinates

The centered chart measure construction is specialized directly to an
arbitrary intrinsic Riemannian metric.  It retains the exact affine Haar
factor and needs no immersion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCenteredAreaMeasure

open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open FullChartCenteredAreaMeasure WeakCotangentRiemannian
open RiemannianChartArea

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "D" => planeTarget e z c
local notation "p" => point e z c

/-- Intrinsic area density on the literal centered chart target. -/
def areaMeasure : Measure CoordinatePlane :=
  (volume.restrict D).withDensity
    (fun y ↦ ENNReal.ofReal (area I b c (p y)))

/-- The global chart density becomes the intrinsic area density after
centering. -/
theorem density_eq_area {y : CoordinatePlane} (hy : y ∈ D) :
    riemannianChartDensity I b c ((T).symm y) =
      ENNReal.ofReal (area I b c (p y)) := by
  rw [point_eq_inverse e z c hy]
  exact chartDensity_eq I b c (inverse_mem_target e z c hy)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Exact centered image of the density-weighted model chart measure. -/
theorem map_weighted_chart :
    Measure.map T
        ((μ.withDensity (riemannianChartDensity I b c)).restrict
          (extChartAt I c).target) =
      haarFactor μ volume (coordinateFrame e) • areaMeasure e z c := by
  rw [AffineHaarIntegration.map_withDensity_restrict μ volume (coordinateFrame e)
    (-coordinateFrame e z) (measurable_riemannianChartDensity I b c)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e z c)] with y hy
  exact density_eq_area e z c hy

/-- Restriction of intrinsic Riemannian volume is the pushforward of the
centered intrinsic area, with the exact Haar factor. -/
theorem riemannianMeasure_restrict_eq_map :
    (Pointwise.riemannianMeasure I μ b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source =
      haarFactor μ volume (coordinateFrame e) •
        Measure.map p (areaMeasure e z c) := by
  let ν := (μ.withDensity (riemannianChartDensity I b c)).restrict
    (extChartAt I c).target
  have hself : ((extChartAt I c).symm.trans (extChartAt I c)).target =
      (extChartAt I c).target := by
    rw [ext_coord_change_target_eq]
    exact inter_eq_left.mpr (fun _ hy ↦ (extChartAt I c).map_target hy)
  have hm := riemannianMeasure_restrict_overlap_eq_map I μ b c c
  rw [inter_self, hself] at hm
  have he : Measure.map (extChartAt I c).symm ν =
      Measure.map (chartPull I c) ν := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with v hv
    exact (chartPull_eqOn c hv).symm
  have ht : Measure.map p (Measure.map T ν) =
      Measure.map (chartPull I c) ν := by
    rw [Measure.map_map (measurable_point e z c) (T).continuous.measurable]
    congr 1
    funext v
    simp only [point, comp_apply, Homeomorph.symm_apply_apply]
  change (SteklovLean.riemannianMeasure I μ b).restrict _ = _
  rw [hm, he, ← ht, map_weighted_chart e z c μ, Measure.map_smul _ (measurable_point e z c).aemeasurable]

omit μ [μ.IsAddHaarMeasure] in
/-- For the half-space basis Haar measure, the centered physical measure
identity has no residual normalization factor. -/
theorem riemannianMeasure_basisHaar_restrict :
    (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source =
      Measure.map p (areaMeasure e z c) := by
  simpa only [FullChartHaarNormalization.haarFactor_basisHaar, one_smul] using
    riemannianMeasure_restrict_eq_map e z c (halfSpaceBasis e).addHaar

end SteklovLean.RiemannianCenteredAreaMeasure

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict
