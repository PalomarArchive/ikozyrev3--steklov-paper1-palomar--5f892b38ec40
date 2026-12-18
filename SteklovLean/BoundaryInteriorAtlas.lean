module

public import SteklovLean.InvariantWeakW22
public import SteklovLean.CoordinateWeakD1
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-!
# Full chart covers and almost-everywhere interior covers

The manifold boundary is null for the repository's Riemannian measure and for
every density used to weight that measure. A countable cover by full chart sources
therefore yields an almost-everywhere cover by honest open Euclidean chart parts.
Full chart sources retain every physical boundary point. No boundaryless-manifold
assumption or all-points interior cover is made.

These results supply the atlas/measure part of the weak-carrier repair. They do
not construct a Sobolev trace, identify a completion, or assert that a weak
identity tested in an open interior automatically extends to boundary-touching
test supports.
-/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryInteriorAtlas

open ClosableManifold GenuineWeakW22 InvariantWeakW22 CoordinateWeakD1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- Within a full chart, its open Euclidean part represents exactly the interior
manifold points. -/
theorem mem_chartU_iff_isInteriorPoint (c p : M)
    (hp : p ∈ (extChartAt I c).source) :
    extChartAt I c p ∈ chartU I c ↔ I.IsInteriorPoint p := by
  have hs : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using hp
  have hi := I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas H c) hs
  constructor
  · intro h
    apply hi.mpr
    exact (chartAt H c).mem_interior_extend_target ((chartAt H c).mapsTo hs) h.2
  · intro h
    exact ⟨(extChartAt I c).map_source hp,
      OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ (hi.mp h)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The image of a manifold boundary point in any chart belongs to the boundary
of the model range, not to its Euclidean interior. -/
theorem chart_boundary_image_subset (c : M) :
    extChartAt I c '' (I.boundary M ∩ (extChartAt I c).source) ⊆ frontier (range I) := by
  rintro _ ⟨p, ⟨hb, hs⟩, rfl⟩
  rw [I.isClosed_range.frontier_eq]
  refine ⟨extChartAt_target_subset_range c ((extChartAt I c).map_source hs), ?_⟩
  intro hi
  have hp : I.IsInteriorPoint p := (mem_chartU_iff_isInteriorPoint I c p hs).mp
    ⟨(extChartAt I c).map_source hs, hi⟩
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint p).mp hp hb

section WeightedMeasure

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- The entire manifold boundary is null for every weighted Riemannian measure.
No regularity or positivity of the density is needed for null-set preservation. -/
theorem weighted_boundary_eq_zero (w : M → ℝ≥0∞) :
    (Pointwise.riemannianMeasure I μ b).withDensity w (I.boundary M) = 0 := by
  apply measure_null_of_locally_null
  intro p _
  refine ⟨I.boundary M ∩ (extChartAt I p).source, ?_, ?_⟩
  · simpa only [extChartAt_source] using
      inter_mem_nhdsWithin (I.boundary M)
        ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))
  · apply withDensity_eq_zero_of_image_null I μ b p w
    · exact (I.isClosed_boundary (n := ∞) (by simp)).measurableSet.inter
        (by simpa only [extChartAt_source] using (chartAt H p).open_source.measurableSet)
    · simpa only [extChartAt_source] using
        (inter_subset_right : I.boundary M ∩ (extChartAt I p).source ⊆ _)
    · exact measure_mono_null (chart_boundary_image_subset I p)
        (measure_frontier_range_eq_zero I μ)

/-- Interior points have full weighted volume even when the physical boundary
is nonempty. -/
theorem ae_isInteriorPoint (w : M → ℝ≥0∞) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w, I.IsInteriorPoint p := by
  rw [ae_iff]
  have hs : {p : M | ¬I.IsInteriorPoint p} = I.boundary M := by
    ext p
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint p).symm
  rw [hs]
  exact weighted_boundary_eq_zero I μ b w

end WeightedMeasure

/-- A genuine countable chart-source cover of every point, including boundary
points. Existence below uses only second countability and nonemptiness. -/
structure CountableChartCover where
  centres : ℕ → M
  cover : ∀ p, ∃ n, p ∈ (extChartAt I (centres n)).source

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] in
/-- The countable full cover is constructed, rather than assumed as an analytic
package field. Nonemptiness is needed only to index chart centres by ℕ. -/
theorem exists_countableChartCover [Nonempty M] :
    Nonempty (CountableChartCover (M := M) I) := by
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun p : M ↦ (chartAt H p).source) (fun p ↦ (chartAt H p).open_source)
    (fun p _ ↦ mem_iUnion.mpr ⟨p, mem_chart_source H p⟩)
  refine ⟨⟨c, fun p ↦ ?_⟩⟩
  simpa only [mem_iUnion, extChartAt_source] using hc (mem_univ p)

namespace CountableChartCover

variable (C : CountableChartCover (M := M) I)

/-- The existing raw atlas interface can use full chart sources without losing
any boundary point. -/
def fullAtlas : WeakW22Atlas (M := M) I where
  centres := C.centres
  patch := fun n ↦ (extChartAt I (C.centres n)).source
  patch_measurable := fun n ↦ by
    simpa only [extChartAt_source] using (chartAt H (C.centres n)).open_source.measurableSet
  patch_subset_source := fun _ ↦ Subset.rfl
  cover := C.cover

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology M] [IsManifold I ∞ M] in
/-- The full raw atlas really uses the full extended-chart target as its model
patch; replacing its weak test domain by an interior is not implicit. -/
theorem modelPatch_fullAtlas (n : ℕ) :
    WeakW22Atlas.modelPatch I (C.fullAtlas I) n = (extChartAt I (C.centres n)).target :=
  (extChartAt I (C.centres n)).image_source_eq_target

/-- The part of each full chart on which ordinary Euclidean weak derivatives
are tested. -/
def interiorPatch (n : ℕ) : Set M :=
  (extChartAt I (C.centres n)).source ∩ I.interior M

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem interiorPatch_eq_chartPatch (n : ℕ) :
    C.interiorPatch I n = chartPatch I (C.centres n) (chartU I (C.centres n)) := by
  ext p
  constructor
  · rintro ⟨hs, hi⟩
    exact ⟨hs, (mem_chartU_iff_isInteriorPoint I (C.centres n) p hs).mpr hi⟩
  · rintro ⟨hs, hi⟩
    exact ⟨hs, (mem_chartU_iff_isInteriorPoint I (C.centres n) p hs).mp hi⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The open Euclidean domain of the interior patch is exactly chartU. -/
theorem image_interiorPatch_eq_chartU (n : ℕ) :
    extChartAt I (C.centres n) '' C.interiorPatch I n = chartU I (C.centres n) := by
  apply Subset.antisymm
  · rintro _ ⟨p, ⟨hs, hi⟩, rfl⟩
    exact (mem_chartU_iff_isInteriorPoint I (C.centres n) p hs).mpr hi
  · intro z hz
    have hs := (extChartAt I (C.centres n)).map_target hz.1
    have hinv := (extChartAt I (C.centres n)).right_inv hz.1
    refine ⟨(extChartAt I (C.centres n)).symm z, ⟨hs, ?_⟩, hinv⟩
    apply (mem_chartU_iff_isInteriorPoint I (C.centres n) _ hs).mp
    rwa [hinv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- Interior patches are open on the original manifold with boundary. -/
theorem isOpen_interiorPatch (n : ℕ) : IsOpen (C.interiorPatch I n) := by
  apply IsOpen.inter
  · simpa only [extChartAt_source] using (chartAt H (C.centres n)).open_source
  · exact I.isOpen_interior (n := ∞) (by simp)

section WeightedMeasure

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

omit [μ.IsAddHaarMeasure] in
/-- The repaired weak test domain of a full chart is exactly its honest open
Euclidean part. -/
theorem testDomain_fullAtlas (n : ℕ) :
    WeakW22Atlas.testDomain I (C.fullAtlas I) n = chartU I (C.centres n) := by
  rw [WeakW22Atlas.testDomain, C.modelPatch_fullAtlas I n]
  apply Subset.antisymm
  · intro z hz
    exact ⟨interior_subset hz,
      OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hz⟩
  · intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_chartU I (C.centres n)).mem_nhds hz)
        (chartU_subset_target I (C.centres n)))

/-- The honest interior patches cover almost every point for each of the
weighted volume measures used in the Sobolev graph norm. -/
theorem ae_cover_interior (w : M → ℝ≥0∞) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w,
      ∃ n, p ∈ C.interiorPatch I n := by
  filter_upwards [ae_isInteriorPoint I μ b w] with p hp
  obtain ⟨n, hn⟩ := C.cover p
  exact ⟨n, hn, hp⟩

/-- Removing the manifold boundary does not change any local weighted volume
measure. It does not remove the boundary from the underlying manifold. -/
theorem restrict_interiorPatch_eq_fullAtlas (w : M → ℝ≥0∞) (n : ℕ) :
    ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict (C.interiorPatch I n) =
      ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        ((C.fullAtlas I).patch n) := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_isInteriorPoint I μ b w] with p hp
  exact propext ⟨And.left, fun hs ↦ ⟨hs, hp⟩⟩

/-- The literal chartU patch used in coordinate packages has the same weighted
volume measure as the full chart source. -/
theorem restrict_chartPatch_eq_fullAtlas (w : M → ℝ≥0∞) (n : ℕ) :
    ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (chartPatch I (C.centres n) (chartU I (C.centres n))) =
      ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        ((C.fullAtlas I).patch n) := by
  rw [← C.interiorPatch_eq_chartPatch I n]
  exact C.restrict_interiorPatch_eq_fullAtlas I μ b w n

/-- The same null-boundary removal is valid on every overlap, so weak chart
compatibility can be transported to the full chart-source cover. -/
theorem restrict_interiorOverlap_eq_fullAtlas (w : M → ℝ≥0∞) (n m : ℕ) :
    ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (C.interiorPatch I n ∩ C.interiorPatch I m) =
      ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        ((C.fullAtlas I).patch n ∩ (C.fullAtlas I).patch m) := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_isInteriorPoint I μ b w] with p hp
  exact propext ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, hp⟩, ⟨h.2, hp⟩⟩⟩

end WeightedMeasure

end CountableChartCover

section ConstructedCover

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- The boundary-compatible replacement for the old all-points interior-cover
contract is derived from the manifold, for all weights simultaneously. -/
theorem exists_countable_interior_chart_cover [Nonempty M] :
    ∃ (centres : ℕ → M) (V : ℕ → Set E),
      (∀ n, IsOpen (V n)) ∧
      (∀ n, V n ⊆ chartU I (centres n)) ∧
      (∀ p, ∃ n, p ∈ (extChartAt I (centres n)).source) ∧
      ∀ w : M → ℝ≥0∞,
        ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w,
          ∃ n, p ∈ chartPatch I (centres n) (V n) := by
  obtain ⟨C⟩ := exists_countableChartCover (M := M) I
  refine ⟨C.centres, fun n ↦ chartU I (C.centres n),
    fun n ↦ isOpen_chartU I (C.centres n), fun _ ↦ Subset.rfl, C.cover, ?_⟩
  intro w
  simpa only [C.interiorPatch_eq_chartPatch I] using C.ae_cover_interior I μ b w

end ConstructedCover

/-- info: 'SteklovLean.BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_chartU_iff_isInteriorPoint

/-- info: 'SteklovLean.BoundaryInteriorAtlas.chart_boundary_image_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_boundary_image_subset

/-- info: 'SteklovLean.BoundaryInteriorAtlas.weighted_boundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_boundary_eq_zero

/-- info: 'SteklovLean.BoundaryInteriorAtlas.ae_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_isInteriorPoint

/-- info: 'SteklovLean.BoundaryInteriorAtlas.exists_countableChartCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_countableChartCover

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.fullAtlas

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.modelPatch_fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.modelPatch_fullAtlas

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.interiorPatch_eq_chartPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.interiorPatch_eq_chartPatch

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.image_interiorPatch_eq_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.image_interiorPatch_eq_chartU

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.isOpen_interiorPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.isOpen_interiorPatch

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.ae_cover_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.ae_cover_interior

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.restrict_interiorPatch_eq_fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.restrict_interiorPatch_eq_fullAtlas

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.restrict_interiorOverlap_eq_fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.restrict_interiorOverlap_eq_fullAtlas

/-- info: 'SteklovLean.BoundaryInteriorAtlas.exists_countable_interior_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_countable_interior_chart_cover


/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.testDomain_fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.testDomain_fullAtlas

/-- info: 'SteklovLean.BoundaryInteriorAtlas.CountableChartCover.restrict_chartPatch_eq_fullAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableChartCover.restrict_chartPatch_eq_fullAtlas

end SteklovLean.BoundaryInteriorAtlas
