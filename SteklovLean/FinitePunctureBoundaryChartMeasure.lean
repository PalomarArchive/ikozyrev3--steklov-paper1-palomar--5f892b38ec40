module

public import SteklovLean.FinitePuncturePhysicalConormal
public import SteklovLean.ConformalBoundaryChartMeasure

@[expose] public section

/-! # Exact metric boundary chart length under the actual filling -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureBoundaryChartMeasure
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalNormalDerivativeFormula ConformalSmoothNormalTrace FullChartAffineWeakJet
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))

open ConformalBoundaryChartMeasure ConformalDirichletModelTransport
open FullChartBoundaryParameter FinitePunctureChartedSpace

/-- Length in every lifted old chart is the actual pushforward of original
physical boundary length. The density equality is proved from the same metric
and aligned tangent frames; no measure-transport hypothesis is supplied. -/
theorem chartMeasure_ofOriginal (z : Model2) (c : M)
    (hz : z ∈ frontier (range (𝓡∂ 2))) :
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  chartMeasure (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2)
      (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) z (ofOriginal c) =
    Measure.map (ofOriginal : M → Filling (M := M) (J := J))
      (chartMeasure (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) (metricAtOne g) z c) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let e := ContinuousLinearEquiv.refl ℝ Model2
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  have hpoint (t : ℝ) : point (𝓡∂ 2) e z (ofOriginal c : Filling (M := M) (J := J)) t =
      ofOriginal (point (𝓡∂ 2) e z c t) := by
    simp only [point, extChartAt_coe_symm, fillingChartedSpace_chartAt_ofOriginal]
    rfl
  have hparams : parameters (𝓡∂ 2) e z (ofOriginal c : Filling (M := M) (J := J)) =
      parameters (𝓡∂ 2) e z c := by
    unfold parameters
    rw [extChartAt_target_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint c]
  have hρ : density (𝓡∂ 2) e (metricAtOne ghat) z (ofOriginal c) =ᵐ[
      volume.restrict (parameters (𝓡∂ 2) e z c)] density (𝓡∂ 2) e (metricAtOne g) z c := by
    filter_upwards [ae_restrict_mem
      (isOpen_parameters (𝓡∂ 2) e trans_refl_eq.symm z c hz).measurableSet] with t ht
    let q := point (𝓡∂ 2) e z c t
    have hqb : q ∈ (𝓡∂ 2).boundary M :=
      point_mem_boundary (𝓡∂ 2) e trans_refl_eq.symm z c hz ht
    have hframe (v : Model2) :
        chartFrameFib (𝓡∂ 2) (ofOriginal c : Filling (M := M) (J := J)) (ofOriginal q) v =
          chartFrameFib (𝓡∂ 2) c q v := by
      unfold chartFrameFib
      rw [chartFrame_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv c q]
    unfold density
    rw [hpoint]
    dsimp only
    change Real.sqrt (ghat.inner (ofOriginal q)
      (chartFrameFib (𝓡∂ 2) (ofOriginal c) (ofOriginal q) (halfSpaceBasis e 1))
      (chartFrameFib (𝓡∂ 2) (ofOriginal c) (ofOriginal q) (halfSpaceBasis e 1))) = _
    rw [hframe, FinitePuncturePhysicalConormal.inner_at_boundary
      p R geom hp hpInv g μ hconformal hμ r ρ data q hqb]
    rfl
  have hP := aemeasurable_point_length (𝓡∂ 2) e trans_refl_eq.symm (metricAtOne g) z c hz
  have hi : Measurable (ofOriginal : M → Filling (M := M) (J := J)) :=
    (continuous_ofOriginal p R geom.radius_pos).measurable
  change chartMeasure (𝓡∂ 2) e (metricAtOne ghat) z (ofOriginal c) =
    Measure.map ofOriginal (chartMeasure (𝓡∂ 2) e (metricAtOne g) z c)
  unfold chartMeasure
  rw [hparams, withDensity_congr_ae (hρ.mono (fun _ h ↦ congrArg ENNReal.ofReal h)),
    hi.aemeasurable.map_map_of_aemeasurable hP]
  congr 1

end SteklovLean.FinitePunctureBoundaryChartMeasure

/-- info: 'SteklovLean.FinitePunctureBoundaryChartMeasure.chartMeasure_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureBoundaryChartMeasure.chartMeasure_ofOriginal
