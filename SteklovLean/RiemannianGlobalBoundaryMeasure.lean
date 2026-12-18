module

public import SteklovLean.RiemannianPhysicalBoundaryMeasure
public import SteklovLean.FullChartGlobalBoundaryMeasure
public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.FiniteMeasureGluing
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Canonical finite boundary length for an arbitrary intrinsic metric

The finite chart cover and measure gluing are reused from the weighted
construction. The local measures now come from a genuine intrinsic metric,
with their compatibility proved by the actual chart transition. Existence,
uniqueness and atlas independence are outputs, not geometric assumptions.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianGlobalBoundaryMeasure

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover RiemannianPhysicalBoundaryMeasure
open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary
  coreBoundary_subset_source iUnion_coreBoundary)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))

include C in
/-- Finite compact boundary geometry constructs a finite physical measure
whose restriction to every chart source is its actual induced length measure. -/
theorem exists_measure
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃ ν : Measure M, IsFiniteMeasure ν ∧
      ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c g := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  let U (i : Fin r) := coreBoundary e C (P i)
  let μ (i : Fin r) := chartMeasure e (P i).modelPoint (C.centres (P i).chartIndex) g
  have hU (i : Fin r) : MeasurableSet (U i) := (isCompact_coreBoundary e C (P i)).measurableSet
  have hUs (i : Fin r) : U i ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source :=
    coreBoundary_subset_source e C (P i)
  have hcompat (i j : Fin r) : (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j) :=
    restrict_piece_eq e (P i).modelPoint (C.centres (P i).chartIndex) g (P j).modelPoint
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
  · exact isFiniteMeasure_restrict_compact e (P i).modelPoint (C.centres (P i).chartIndex) g
      (P i).modelPoint_mem_frontier (isCompact_coreBoundary e C (P i)) (hUs i) (fun _ hp ↦ hp.2)
  · intro c z hz
    have hB : MeasurableSet (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :=
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet
    have hleftB : (ν.restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict
        (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) =
          ν.restrict (chartAt (EuclideanHalfSpace 2) c).source := by
      rw [Measure.restrict_comm hB, hνB]
    have H : (ν.restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict (⋃ i, U i) =
        (chartMeasure e z c g).restrict (⋃ i, U i) := by
      apply Measure.restrict_iUnion_congr.mpr
      intro i
      calc
        _ = (ν.restrict (U i)).restrict (chartAt (EuclideanHalfSpace 2) c).source :=
          Measure.restrict_comm (hU i)
        _ = ((μ i).restrict (U i)).restrict (chartAt (EuclideanHalfSpace 2) c).source := by rw [hνU i]
        _ = ((μ i).restrict (chartAt (EuclideanHalfSpace 2) c).source).restrict (U i) :=
          (Measure.restrict_comm (hU i)).symm
        _ = ((chartMeasure e z c g).restrict
            (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source).restrict (U i) := by
          rw [show (μ i).restrict (chartAt (EuclideanHalfSpace 2) c).source = _ from
            restrict_sources_eq e (P i).modelPoint (C.centres (P i).chartIndex) g z c
              (P i).modelPoint_mem_frontier hz]
        _ = _ := Measure.restrict_restrict_of_subset (hUs i)
    rwa [hUb, hleftB, restrict_boundary e z c g hz] at H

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
      ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c g)
    (hη : ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
      η.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c g) : ν = η := by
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
        ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c g := by
  obtain ⟨ν, hν⟩ := exists_measure e C g hboundary
  exact ⟨ν, hν, fun η hη ↦ measure_unique e C g hboundary η ν hη.2.1 hν.2.1 hη.2.2 hν.2.2⟩

/-- The chart cover itself is constructed from second countability. No
chosen cover or supplied measure is an input to this existence theorem. -/
theorem exists_unique_measure_of_compact_boundary [SecondCountableTopology M] [Nonempty M]
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃! ν : Measure M, IsFiniteMeasure ν ∧
      ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        ν.restrict (chartAt (EuclideanHalfSpace 2) c).source = chartMeasure e z c g := by
  obtain ⟨A⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  exact exists_unique_measure e A g hboundary

/-- The canonical finite induced length measure on the physical boundary. -/
def boundaryMeasure
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) : Measure M :=
  (exists_unique_measure e C g hboundary).exists.choose

/-- The defining support, finiteness and exact chart identities are proved
by the geometric construction, rather than imposed as analytic input. -/
theorem boundaryMeasure_spec
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    IsFiniteMeasure (boundaryMeasure e C g hboundary) ∧
      (boundaryMeasure e C g hboundary).restrict
        (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = boundaryMeasure e C g hboundary ∧
      ∀ (c : M) (z : E), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        (boundaryMeasure e C g hboundary).restrict (chartAt (EuclideanHalfSpace 2) c).source =
          chartMeasure e z c g :=
  (exists_unique_measure e C g hboundary).exists.choose_spec

/-- The original countable atlas used to choose a finite cover has no
effect on the resulting physical boundary measure. -/
theorem boundaryMeasure_independent_cover
    (D : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    boundaryMeasure e C g hboundary = boundaryMeasure e D g hboundary :=
  measure_unique e C g hboundary _ _ (boundaryMeasure_spec e C g hboundary).2.1
    (boundaryMeasure_spec e D g hboundary).2.1 (boundaryMeasure_spec e C g hboundary).2.2
      (boundaryMeasure_spec e D g hboundary).2.2

/-- A metric modification in the interior preserves the exact boundary
measure whenever its boundary restriction is unchanged. -/
theorem boundaryMeasure_eq_of_boundary_metric_eq
    (g' : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hgg' : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      g.inner p = g'.inner p)
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    boundaryMeasure e C g hboundary = boundaryMeasure e C g' hboundary := by
  apply measure_unique e C g hboundary
  · exact (boundaryMeasure_spec e C g hboundary).2.1
  · exact (boundaryMeasure_spec e C g' hboundary).2.1
  · exact (boundaryMeasure_spec e C g hboundary).2.2
  · intro c z hz
    rw [chartMeasure_eq_of_boundary_metric_eq e z c g g' hgg' hz]
    exact (boundaryMeasure_spec e C g' hboundary).2.2 c z hz

/-- Real L² fields for the actual physical boundary and its induced metric
length measure. Values away from the boundary have measure zero. -/
abbrev BoundaryL2
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :=
  Lp ℝ 2 (boundaryMeasure e C g hboundary)

/-- Exact compatibility with the old physical boundary measure. Thus
reusing the weighted L² theory does not replace its measure. -/
theorem boundaryMeasure_pullback
    (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    boundaryMeasure e C (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) hboundary =
      FullChartGlobalBoundaryMeasure.boundaryMeasure e C F hboundary := by
  apply measure_unique e C (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) hboundary
  · exact (boundaryMeasure_spec e C _ hboundary).2.1
  · exact (FullChartGlobalBoundaryMeasure.boundaryMeasure_spec e C F hboundary).2.1
  · exact (boundaryMeasure_spec e C _ hboundary).2.2
  · intro c z hz
    rw [chartMeasure_pullback]
    exact (FullChartGlobalBoundaryMeasure.boundaryMeasure_spec e C F hboundary).2.2 c z hz

end SteklovLean.RiemannianGlobalBoundaryMeasure

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.exists_unique_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.exists_unique_measure

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_independent_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_independent_cover

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_pullback

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.exists_unique_measure_of_compact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.exists_unique_measure_of_compact_boundary

/-- info: 'SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_eq_of_boundary_metric_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGlobalBoundaryMeasure.boundaryMeasure_eq_of_boundary_metric_eq
