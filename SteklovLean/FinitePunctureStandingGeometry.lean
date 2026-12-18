module

public import SteklovLean.FinitePunctureCompactness
public import SteklovLean.FinitePunctureConnectedComponents
public import SteklovLean.FinitePunctureBoundary
public import SteklovLean.FinitePunctureGlobalConformalMultiplier

@[expose] public section

/-!
# The standing compact-core/end geometry of the conformal article

This module packages the topological content of the article's standing
hypotheses in one place.  Compactness of truncated cores and local separation
of an old point from the zero end-coordinate are retained as distinct fields:
the former alone does not rule out attaching a duplicate centre at a finite
old point.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureStandingGeometry

open ConformalMetricPatching FinitePunctureValueGluing
  FinitePunctureTopology FinitePunctureOpenCharts
  FinitePunctureCompactness FinitePunctureHausdorff
  FinitePunctureConnectedComponents FinitePunctureBoundary
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureCutoffFamily
  FinitePunctureConformalMetricOverlap FinitePunctureGlobalMetricSmooth
  FinitePunctureGlobalConformalMultiplier

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The exact topological part of the article's standing hypotheses.

The end sources form the complement of a compact core containing the physical
boundary.  All positive truncations are compact, and `atInfinity` records the
logically separate local properness of the puncture coordinate at zero. -/
structure StandingEndGeometry [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) where
  radius_pos : ∀ l, 0 < R l
  target_eq : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}
  source_disjoint : ∀ {l k : J}, l ≠ k →
    Disjoint (p l).source (p k).source
  core : Set M
  core_compact : IsCompact core
  boundary_subset_core : (𝓡∂ 2).boundary M ⊆ core
  outside_core_eq : coreᶜ = ⋃ l, (p l).source
  truncationRadius : J → ℝ
  truncationRadius_pos : ∀ l, 0 < truncationRadius l
  truncationRadius_lt : ∀ l, truncationRadius l < R l
  truncatedCore_compact : IsCompact (truncatedCore p truncationRadius)
  atInfinity : PuncturesLieAtInfinity p R

/-- Assemble `StandingEndGeometry` directly from the literal compact-core and
end hypotheses of the article.  The stored truncation is `R_l / 2`, so the
constructor requests only that one compact truncation supplied by the
article's stronger every-truncation hypothesis.  `hinfinity` is the local
topological formulation of the article's phrase that the punctures lie at
infinity. -/
def StandingEndGeometry.ofArticleHypotheses [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (p l).source (p k).source)
    (core : Set M) (hcore : IsCompact core)
    (hboundary : (𝓡∂ 2).boundary M ⊆ core)
    (houtside : coreᶜ = ⋃ l, (p l).source)
    (htruncated : IsCompact (truncatedCore p (fun l ↦ R l / 2)))
    (hinfinity : PuncturesLieAtInfinity p R) :
    StandingEndGeometry p R where
  radius_pos := hR
  target_eq := htarget
  source_disjoint := hdisjoint
  core := core
  core_compact := hcore
  boundary_subset_core := hboundary
  outside_core_eq := houtside
  truncationRadius := fun l ↦ R l / 2
  truncationRadius_pos := fun l ↦ by linarith [hR l]
  truncationRadius_lt := fun l ↦ by linarith [hR l]
  truncatedCore_compact := htruncated
  atInfinity := hinfinity

namespace StandingEndGeometry

variable [Fintype J]
  {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
  (geom : StandingEndGeometry p R)

include geom

/-- Every end source lies outside the compact core. -/
theorem source_subset_compl_core (l : J) :
    (p l).source ⊆ geom.coreᶜ := by
  intro q hq
  rw [geom.outside_core_eq]
  exact Set.mem_iUnion.2 ⟨l, hq⟩

/-- The compact core and each end source are disjoint. -/
theorem disjoint_core_source (l : J) :
    Disjoint geom.core (p l).source := by
  exact Set.disjoint_left.2 fun _ hcore hsource ↦
    (geom.source_subset_compl_core l hsource) hcore

/-- The physical boundary is disjoint from every end source. -/
theorem endSourcesAvoidBoundary : EndSourcesAvoidBoundary p := by
  intro l
  exact (geom.disjoint_core_source l).mono geom.boundary_subset_core
    (Subset.rfl)

/-- The finite puncture filling is compact from the packaged standing
geometry. -/
theorem compactSpace_filling :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    CompactSpace (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply compactSpaceFilling_of_isCompact_truncatedCore
    p R geom.truncationRadius geom.radius_pos
  · intro l
    exact (geom.truncationRadius_pos l).le
  · exact geom.truncationRadius_lt
  · exact geom.target_eq
  · exact geom.truncatedCore_compact

/-- The finite puncture filling is Hausdorff from the packaged standing
geometry. -/
theorem t2Space_filling [T2Space M] :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    T2Space (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact FinitePunctureHausdorff.t2Space_filling p R geom.radius_pos
    geom.target_eq geom.source_disjoint geom.atInfinity

/-- If every original connected component meets the physical boundary, the
same is true after filling all punctures. -/
theorem everyComponentMeetsBoundary_filling
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    ∀ x : Filling (M := M) (J := J),
      ∃ b ∈ connectedComponent x,
        b ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  have hmap {a b : M} (hab : a ∈ connectedComponent b) :
      (ofOriginal a : Filling (M := M) (J := J)) ∈
        connectedComponent (ofOriginal b) := by
    apply ConnectedComponents.coe_eq_coe'.1
    have heq := congrArg
      (continuous_ofOriginal p R geom.radius_pos).connectedComponentsMap
      (ConnectedComponents.coe_eq_coe'.2 hab)
    exact heq
  have hboundary :
      (𝓡∂ 2).boundary (Filling (M := M) (J := J)) =
        ofOriginal '' (𝓡∂ 2).boundary M :=
    boundary_filling_eq_image p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv
  intro x
  cases x with
  | inl q =>
      rcases hcomponent q with ⟨b, hbComponent, hbBoundary⟩
      refine ⟨ofOriginal b, hmap hbComponent, ?_⟩
      rw [hboundary]
      exact ⟨b, hbBoundary, rfl⟩
  | inr l =>
      let base := endBasepoint p R geom.radius_pos geom.target_eq l
      have hbase : base ∈ (p l).source :=
        endBasepoint_mem_source p R geom.radius_pos geom.target_eq l
      rcases hcomponent base with ⟨b, hbComponent, hbBoundary⟩
      have hbToBase := hmap hbComponent
      have hbaseToPuncture : (ofOriginal base : Filling (M := M) (J := J)) ∈
          connectedComponent (puncture l) :=
        ofOriginal_base_mem_connectedComponent_puncture
          p R geom.radius_pos geom.target_eq (fun k ↦
            endBasepoint p R geom.radius_pos geom.target_eq k)
          (endBasepoint_mem_source p R geom.radius_pos geom.target_eq) l
      refine ⟨ofOriginal b, ?_, ?_⟩
      · apply ConnectedComponents.coe_eq_coe'.1
        exact (ConnectedComponents.coe_eq_coe'.2 hbToBase).trans
          (ConnectedComponents.coe_eq_coe'.2 hbaseToPuncture)
      · rw [hboundary]
        exact ⟨b, hbBoundary, rfl⟩

/-- Every cutoff family associated with the ends gives a conformal multiplier
equal to one on an open neighborhood of the physical boundary. -/
theorem exists_open_boundaryNeighborhood_eq_one
    [T2Space M] (r ρ : J → ℝ) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    ∃ U : Set M, IsOpen U ∧ (𝓡∂ 2).boundary M ⊆ U ∧
      Set.EqOn (globalConformalMultiplier p data) 1 U := by
  exact FinitePunctureGlobalConformalMultiplier.exists_open_boundaryNeighborhood_eq_one
    p R r ρ geom.radius_pos geom.target_eq geom.source_disjoint
      geom.atInfinity geom.endSourcesAvoidBoundary data

/-- The conformal factor supplied by the cutoff construction is globally
`C∞` on the original surface. -/
theorem contMDiff_globalConformalMultiplier
    [T2Space M] (r ρ : J → ℝ)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (globalConformalMultiplier p data) := by
  exact FinitePunctureGlobalConformalMultiplier.contMDiff_globalConformalMultiplier
    p R r ρ geom.radius_pos geom.target_eq geom.source_disjoint
      geom.atInfinity hp data

/-- The global conformal factor is everywhere strictly positive. -/
theorem globalConformalMultiplier_pos
    (r ρ : J → ℝ) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M) :
    0 < globalConformalMultiplier p data q := by
  exact FinitePunctureGlobalConformalMultiplier.globalConformalMultiplier_pos
    p R geom.target_eq geom.source_disjoint data q

/-- The smooth Riemannian metric on the compactification, with all topological
premises supplied by the single standing-geometry package. -/
def compactifiedMetric
    [T2Space M] [Nonempty M]
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  exact globalPatchedRiemannianMetric p R geom.radius_pos geom.target_eq
    geom.source_disjoint geom.atInfinity hp hpInv g μ hconformal hμ r ρ data

/-- The article's conformal factor is smooth and positive, with the metric
identity read directly on tangent vectors of the original surface. -/
theorem compactifiedMetric_pullback_eq
    [T2Space M] [Nonempty M]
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
    (q : M) (v w : TangentSpace (𝓡∂ 2) q) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    let e := FinitePunctureSmoothEmbedding.ofOriginalTangentEquiv
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv q
    (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data).inner
        (ofOriginal q) (e v) (e w) =
      globalConformalMultiplier p data q * g.inner q v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  exact globalPatchedInner_pullback_eq_multiplier_mul
    p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv g μ
      hconformal r ρ data q v w

end StandingEndGeometry

end SteklovLean.FinitePunctureStandingGeometry

section AxiomCheck

open SteklovLean.FinitePunctureStandingGeometry

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.compactSpace_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.compactSpace_filling

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.t2Space_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.t2Space_filling

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.everyComponentMeetsBoundary_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.everyComponentMeetsBoundary_filling

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.exists_open_boundaryNeighborhood_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.exists_open_boundaryNeighborhood_eq_one

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.contMDiff_globalConformalMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.contMDiff_globalConformalMultiplier

/-- info: 'SteklovLean.FinitePunctureStandingGeometry.StandingEndGeometry.compactifiedMetric_pullback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StandingEndGeometry.compactifiedMetric_pullback_eq

end AxiomCheck
