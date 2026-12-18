module

public import SteklovLean.FinitePuncturePhysicalBoundaryMeasure
public import SteklovLean.L2MeasurableEmbeddingEquiv

@[expose] public section

/-! # Physical boundary L2 isometries for the actual compact filling -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureBoundaryL2Equiv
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

/-- Pullback along the actual inclusion identifies the entire physical
boundary L2 spaces. It is an isometric equivalence for real or complex scalars;
no surjectivity of the original-to-filled point inclusion is needed. -/
theorem exists_equiv (𝕜 : Type*) [NormedField 𝕜] :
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
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  ∃ U : Lp 𝕜 2 νhat ≃ₗᵢ[𝕜] Lp 𝕜 2 ν,
    ∀ v : Lp 𝕜 2 νhat, (U v : M → 𝕜) =ᵐ[ν]
      (v : Filling (M := M) (J := J) → 𝕜) ∘ ofOriginal := by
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
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  let incl : M → Filling (M := M) (J := J) := ofOriginal
  have hi : MeasurableEmbedding incl :=
    (isOpenEmbedding_ofOriginal p R geom.radius_pos geom.target_eq).measurableEmbedding
  have hmp : MeasurePreserving incl ν νhat := ⟨hi.measurable,
    FinitePuncturePhysicalBoundaryMeasure.boundaryMeasure_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data⟩
  exact ⟨L2MeasurableEmbeddingEquiv.equiv hi hmp,
    L2MeasurableEmbeddingEquiv.equiv_ae hi hmp⟩

end SteklovLean.FinitePunctureBoundaryL2Equiv

/-- info: 'SteklovLean.FinitePunctureBoundaryL2Equiv.exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureBoundaryL2Equiv.exists_equiv
