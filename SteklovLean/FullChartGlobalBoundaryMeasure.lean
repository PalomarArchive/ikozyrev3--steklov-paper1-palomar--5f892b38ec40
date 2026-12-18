module

public import SteklovLean.FullChartPhysicalBoundaryMeasure
public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.FiniteMeasureGluing
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# A canonical finite length measure on the actual physical boundary

The compact boundary supplies finite physical cores. Their genuine chart
measures agree on intersections, so a disjoint refinement glues them. The
result has the exact induced length reading in every full boundary chart,
is finite and is uniquely determined, independently of the chosen cover.
Its real L² space is a space of fields on the actual manifold boundary.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartGlobalBoundaryMeasure

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartPhysicalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The actual boundary portion of a constructed compact physical core. -/
def coreBoundary (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) : Set M :=
  P.core ∩ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Each physical boundary core is compact. -/
theorem isCompact_coreBoundary (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    IsCompact (coreBoundary e C P) :=
  P.compact_core.inter_right (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- Every physical core is in its full chart source. -/
theorem coreBoundary_subset_source (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    coreBoundary e C P ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
  intro p hp
  simpa only [extChartAt_source] using P.core_subset_source hp.1

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- An actual covering family of open patch regions also covers exactly
the physical boundary by its compact boundary cores. -/
theorem iUnion_coreBoundary {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (hcover : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region) :
    (⋃ i, coreBoundary e C (P i)) = ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
  apply Subset.antisymm
  · exact iUnion_subset (fun _ _ hp ↦ hp.2)
  · intro p hp
    obtain ⟨i, hi⟩ := hcover p hp
    exact mem_iUnion.mpr ⟨i, (P i).region_subset_core hi, hp⟩

include C in
/-- Finite compact boundary geometry constructs a finite physical measure
whose restriction to every chart source is its actual induced length measure. -/
theorem exists_measure
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃ ν : Measure M, IsFiniteMeasure ν ∧
      ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c F := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  let U (i : Fin r) := coreBoundary e C (P i)
  let μ (i : Fin r) := chartMeasure e (P i).modelPoint (C.centres (P i).chartIndex) F
  have hU (i : Fin r) : MeasurableSet (U i) := (isCompact_coreBoundary e C (P i)).measurableSet
  have hUs (i : Fin r) : U i ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source :=
    coreBoundary_subset_source e C (P i)
  have hcompat (i j : Fin r) : (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j) :=
    restrict_piece_eq e (P i).modelPoint (C.centres (P i).chartIndex) F (P j).modelPoint
      (C.centres (P j).chartIndex) (P i).modelPoint_mem_frontier (P j).modelPoint_mem_frontier
      (fun _ hp ↦ hUs i hp.1) (fun _ hp ↦ hUs j hp.2)
  let ν := FiniteMeasureGluing.glue U μ
  have hνU (i : Fin r) : ν.restrict (U i) = (μ i).restrict (U i) :=
    FiniteMeasureGluing.restrict_glue U μ hU hcompat i
  have hUb : (⋃ i, U i) = ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M :=
    iUnion_coreBoundary e C P hcover
  have hνB : ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν := by
    rw [← hUb]
    exact FiniteMeasureGluing.restrict_union U μ hU
  refine ⟨ν, FiniteMeasureGluing.isFiniteMeasure_glue U μ (fun i ↦ ?_), hνB, ?_⟩
  · exact isFiniteMeasure_restrict_compact e (P i).modelPoint (C.centres (P i).chartIndex) F
      (P i).modelPoint_mem_frontier (isCompact_coreBoundary e C (P i)) (hUs i) (fun _ hp ↦ hp.2)
  · intro c z hz
    have hB : MeasurableSet (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :=
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet
    have hleftB : (ν.restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict
        (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) =
          ν.restrict (chartAt (EuclideanHalfSpace 2) c).source := by
      rw [Measure.restrict_comm hB, hνB]
    have H : (ν.restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict (⋃ i, U i) =
        (chartMeasure e z c F).restrict (⋃ i, U i) := by
      apply Measure.restrict_iUnion_congr.mpr
      intro i
      calc
        _ = (ν.restrict (U i)).restrict (chartAt (EuclideanHalfSpace 2) c).source :=
          Measure.restrict_comm (hU i)
        _ = ((μ i).restrict (U i)).restrict (chartAt (EuclideanHalfSpace 2) c).source := by rw [hνU i]
        _ = ((μ i).restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict (U i) :=
          (Measure.restrict_comm (hU i)).symm
        _ = ((chartMeasure e z c F).restrict
            (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source).restrict (U i) := by
          rw [show (μ i).restrict (chartAt (EuclideanHalfSpace 2) c).source = _ from
            restrict_sources_eq e (P i).modelPoint (C.centres (P i).chartIndex) F z c
              (P i).modelPoint_mem_frontier hz]
        _ = _ := Measure.restrict_restrict_of_subset (hUs i)
    rwa [hUb, hleftB, restrict_boundary e z c F hz] at H

include C in
omit [BorelSpace M] [T2Space M] in
/-- Support on the actual boundary and the true chart readings determine
the global measure uniquely. No finiteness assumption is needed for uniqueness. -/
theorem measure_unique
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (ν η : Measure M)
    (hνB : ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν)
    (hηB : η.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = η)
    (hν : ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
      ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c F)
    (hη : ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
      η.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c F) : ν = η := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  have H : ν.restrict (⋃ i, coreBoundary e C (P i)) = η.restrict (⋃ i, coreBoundary e C (P i)) := by
    apply Measure.restrict_iUnion_congr.mpr
    intro i
    exact Measure.restrict_congr_mono (coreBoundary_subset_source e C (P i))
      ((hν _ _ (P i).modelPoint_mem_frontier).trans (hη _ _ (P i).modelPoint_mem_frontier).symm)
  rwa [iUnion_coreBoundary e C P hcover, hνB, hηB] at H

include C in
/-- Existence and uniqueness refer to the actual metric length readings
in every full chart of the physical manifold. -/
theorem exists_unique_measure
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃! ν : Measure M, IsFiniteMeasure ν ∧
      ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c F := by
  obtain ⟨ν, hν⟩ := exists_measure e C F hboundary
  exact ⟨ν, hν, fun η hη ↦ measure_unique e C F hboundary η ν hη.2.1 hν.2.1 hη.2.2 hν.2.2⟩

/-- The canonical finite induced length measure on the physical boundary. -/
def boundaryMeasure
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) : Measure M :=
  (exists_unique_measure e C F hboundary).exists.choose

/-- The defining support, finiteness and exact chart identities are proved
by the geometric construction, rather than imposed as analytic input. -/
theorem boundaryMeasure_spec
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    IsFiniteMeasure (boundaryMeasure e C F hboundary) ∧
      (boundaryMeasure e C F hboundary).restrict
        (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = boundaryMeasure e C F hboundary ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        (boundaryMeasure e C F hboundary).restrict (chartAt (EuclideanHalfSpace 2) c).source =
          chartMeasure e z c F :=
  (exists_unique_measure e C F hboundary).exists.choose_spec

/-- The original countable atlas used to choose a finite cover has no
effect on the resulting physical boundary measure. -/
theorem boundaryMeasure_independent_cover
    (D : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    boundaryMeasure e C F hboundary = boundaryMeasure e D F hboundary :=
  measure_unique e C F hboundary _ _ (boundaryMeasure_spec e C F hboundary).2.1
    (boundaryMeasure_spec e D F hboundary).2.1 (boundaryMeasure_spec e C F hboundary).2.2
      (boundaryMeasure_spec e D F hboundary).2.2

/-- Real L² fields for the actual physical boundary and its induced metric
length measure. Values away from the boundary have measure zero. -/
abbrev BoundaryL2
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :=
  Lp ℝ 2 (boundaryMeasure e C F hboundary)

end SteklovLean.FullChartGlobalBoundaryMeasure

section AxiomCheck

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.coreBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.coreBoundary


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.isCompact_coreBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.isCompact_coreBoundary


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.coreBoundary_subset_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.coreBoundary_subset_source


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.iUnion_coreBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.iUnion_coreBoundary


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.exists_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.exists_measure


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.measure_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.measure_unique


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.exists_unique_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.exists_unique_measure


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure_spec


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure_independent_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryMeasure_independent_cover


/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.BoundaryL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.BoundaryL2

end AxiomCheck
