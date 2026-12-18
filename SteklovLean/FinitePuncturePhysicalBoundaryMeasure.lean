module

public import SteklovLean.FinitePunctureBoundaryChartMeasure

@[expose] public section

/-! # Canonical boundary length is preserved by the actual filling -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePuncturePhysicalBoundaryMeasure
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

open FinitePunctureBoundary

/-- The pushforward of the original canonical metric length is exactly the
canonical length of the compact filling. Both boundary compactness proofs are
constructed, and equality follows from the proved physical chart measures. -/
theorem boundaryMeasure_ofOriginal :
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  Measure.map (ofOriginal : M → Filling (M := M) (J := J))
      (ConformalBoundaryMeasure.measure (metricAtOne g) hb) =
    ConformalBoundaryMeasure.measure
      (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb := by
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let e := ContinuousLinearEquiv.refl ℝ Model2
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure (metricAtOne ghat) hhatb
  let incl : M → Filling (M := M) (J := J) := ofOriginal
  have hi : MeasurableEmbedding incl :=
    (isOpenEmbedding_ofOriginal p R geom.radius_pos geom.target_eq).measurableEmbedding
  have hB : (𝓡∂ 2).boundary (Filling (M := M) (J := J)) = incl '' (𝓡∂ 2).boundary M :=
    boundary_filling_eq_image p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  have hhatB : νhat.restrict ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) = νhat :=
    ConformalBoundaryMeasure.measureOf_restrict_boundary (𝓡∂ 2) e trans_refl_eq.symm
      (metricAtOne ghat) hhatb
  have hsource (c : M) :
      (chartAt (EuclideanHalfSpace 2) (incl c)).source =
        incl '' (chartAt (EuclideanHalfSpace 2) c).source := by
    rw [fillingChartedSpace_chartAt_ofOriginal]
    rfl
  have hη : ν = νhat.comap incl := by
    apply measureOf_eq_of_chart_readings (𝓡∂ 2) e trans_refl_eq.symm (metricAtOne g) hb
    · rw [hi.restrict_comap, ← hB, hhatB]
    · intro c z hz
      rw [hi.restrict_comap, ← hsource]
      have hchart := measureOf_restrict_chart (𝓡∂ 2) e trans_refl_eq.symm
        (metricAtOne ghat) hhatb z (incl c) hz
      change νhat.restrict (chartAt (EuclideanHalfSpace 2) (incl c)).source = _ at hchart
      rw [hchart, FinitePunctureBoundaryChartMeasure.chartMeasure_ofOriginal
        p R geom hp hpInv g μ hconformal hμ r ρ data z c hz]
      exact hi.comap_map _
  have hmem : ∀ᵐ q ∂νhat, q ∈ Set.range incl := by
    have hm := ConformalBoundaryMeasure.ae_mem_boundary (metricAtOne ghat) hhatb
    filter_upwards [hm] with q hq
    rw [hB] at hq
    exact image_subset_range _ _ hq
  change Measure.map incl ν = νhat
  rw [hη, hi.map_comap, Measure.restrict_eq_self_of_ae_mem hmem]

end SteklovLean.FinitePuncturePhysicalBoundaryMeasure

/-- info: 'SteklovLean.FinitePuncturePhysicalBoundaryMeasure.boundaryMeasure_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePuncturePhysicalBoundaryMeasure.boundaryMeasure_ofOriginal
