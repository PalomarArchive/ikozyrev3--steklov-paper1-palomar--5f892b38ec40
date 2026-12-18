module

public import SteklovLean.ConformalPhysicalH1Transport
public import SteklovLean.FinitePunctureSobolevPresentations
public import SteklovLean.ConformalSobolevReadingComparison

@[expose] public section

/-! # Exact DtN domain in the original surface's physical Sobolev space

The original surface chooses its own genuine finite charts and smooth
partition. They are lifted to the filling at a common scale, the actual L²
localizations agree under the physical isometry, and compact Rellich gives
the domain. No operator is used to define the Sobolev presentation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalH1Domain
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

open ConformalBoundedDirichletOperator ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
variable
  (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
  (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)

include r ρ data in
/-- The existing original physical DtN has exactly the independently
constructed original-coordinate H¹ domain, with its genuine Sobolev Hilbert
space mapping onto that domain. -/
theorem exists_physical_domain :
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  ∃ A : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm ν,
    (∀ x : Lp ℝ 2 ν,
      x ∈ (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔ A.IsH1 x) ∧
    (ConformalPhysicalWeakDtN.operator
      p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain =
      LinearMap.range (A.physical (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap := by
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
  let e := ContinuousLinearEquiv.refl ℝ Model2
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  obtain ⟨A, B, index, hpoint, hweight⟩ := FinitePunctureSobolevPresentations.exists_matched
    p R geom hp hpInv (metricAtOne g) hb (metricAtOne ghat) hhatb
  obtain ⟨U, hU, hdomain, _, _⟩ := ConformalPhysicalH1Transport.domain_for_presentation
    p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos B
  have hH1 (x : Lp ℝ 2 ν) : A.IsH1 x ↔ B.IsH1 (U.symm x) :=
    ConformalSobolevReadingComparison.isH1_symm_iff (𝓡∂ 2) e trans_refl_eq.symm
      ν νhat A B ofOriginal U hU index hpoint hweight x
  have hd (x : Lp ℝ 2 ν) :
      x ∈ (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔ A.IsH1 x :=
    (hdomain x).trans (hH1 x).symm
  refine ⟨A, hd, ?_⟩
  ext x
  exact (hd x).trans (A.mem_range_physical_iff x).symm

/-- All auxiliary cutoff data are constructed from the standing geometric
hypotheses. The final statement uses only the original physical boundary. -/
theorem exists_physical_domain_of_geometry :
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  ∃ A : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm ν,
    (∀ x : Lp ℝ 2 ν,
      x ∈ (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔ A.IsH1 x) ∧
    (ConformalPhysicalWeakDtN.operator
      p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain =
      LinearMap.range (A.physical (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap := by
  let r : J → ℝ := fun l ↦ R l / 4
  let ρ : J → ℝ := fun l ↦ R l / 2
  have hr : ∀ l, 0 ≤ r l := fun l ↦ (div_pos (geom.radius_pos l) (by norm_num)).le
  have hrρ : ∀ l, r l < ρ l := by
    intro l
    dsimp [r, ρ]
    linarith [geom.radius_pos l]
  have hρR : ∀ l, ρ l < R l := by
    intro l
    dsimp [ρ]
    linarith [geom.radius_pos l]
  obtain ⟨data⟩ := exists_endPatchData_family μ R r ρ hr hrρ hρR hμ hμpos
  exact exists_physical_domain p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos

end SteklovLean.ConformalPhysicalH1Domain

/-- info: 'SteklovLean.ConformalPhysicalH1Domain.exists_physical_domain_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalH1Domain.exists_physical_domain_of_geometry
