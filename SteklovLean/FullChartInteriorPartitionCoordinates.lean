module

public import SteklovLean.FullChartInteriorCompactCover
public import SteklovLean.ChartBridge

@[expose] public section

/-!
# Coordinate representatives of subordinate interior partition weights

A smooth partition weight subordinate to the plateau of an interior compact patch can be read as
one globally smooth Euclidean function.  Its entire topological support stays inside the strict
interior of the patch buffer, and pushing it back through the same chart recovers the original
physical weight everywhere.  This is the geometric adapter needed to feed finite partitions of
unity into the local interior Meyers--Serrin theorem.
-/

noncomputable section

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartInteriorPartitionCoordinates

open ClosableManifold ChartBridge FullChartCompactPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The ambient coordinate reading of one physical partition weight. -/
def coordinateWeight (P : Patch (M := M) I) (q : M → ℝ) : E → ℝ :=
  chartRep I P.centre q

private theorem coordinate_support_subset_cutoff_support
    (P : Patch (M := M) I) {q : M → ℝ}
    (hqsub : tsupport q ⊆ P.region) :
    Function.support (coordinateWeight I P q) ⊆ Function.support P.cutoff := by
  intro y hy
  have hyU : y ∈ chartU I P.centre := by
    by_contra hyU
    exact hy (ChartBridge.chartRep_eq_zero_of_notMem I P.centre q hyU)
  have hqne : q ((extChartAt I P.centre).symm y) ≠ 0 := by
    change coordinateWeight I P q y ≠ 0 at hy
    rw [coordinateWeight, ChartBridge.chartRep_eq_of_mem' I P.centre q hyU] at hy
    exact hy
  have hpreg : (extChartAt I P.centre).symm y ∈ P.region :=
    hqsub (subset_tsupport q hqne)
  have hps : (extChartAt I P.centre).symm y ∈ (chartAt H P.centre).source :=
    by simpa only [extChartAt_source] using P.region_subset_source hpreg
  have hcut : P.cutoff y = 1 := by
    have hone := P.one_on_region hpreg
    rw [Patch.physical, ChartPush.chartPush_eq_of_mem I P.centre P.cutoff hps,
      (extChartAt I P.centre).right_inv hyU.1] at hone
    exact hone
  change P.cutoff y ≠ 0
  rw [hcut]
  exact one_ne_zero

/-- A subordinate weight vanishes outside the physical chart piece over the patch buffer. -/
theorem weight_eq_zero_off_chartPiece
    (P : Patch (M := M) I) {q : M → ℝ}
    (hqsub : tsupport q ⊆ P.region) :
    ∀ p, p ∉ (extChartAt I P.centre).symm '' P.buffer → q p = 0 := by
  intro p hp
  apply image_eq_zero_of_notMem_tsupport
  intro hpt
  have hpreg := hqsub hpt
  have hps : p ∈ (extChartAt I P.centre).source := P.region_subset_source hpreg
  have hone := P.one_on_region hpreg
  have hcut : P.cutoff (extChartAt I P.centre p) = 1 := by
    rw [Patch.physical, ChartPush.chartPush_eq_of_mem I P.centre P.cutoff
      (by simpa only [extChartAt_source] using hps)] at hone
    exact hone
  have hyK : extChartAt I P.centre p ∈ P.buffer := by
    apply P.support_range
    constructor
    · apply subset_tsupport P.cutoff
      change P.cutoff (extChartAt I P.centre p) ≠ 0
      rw [hcut]
      exact (one_ne_zero : (1 : ℝ) ≠ 0)
    · exact extChartAt_target_subset_range P.centre
        ((extChartAt I P.centre).map_source hps)
  exact hp ⟨extChartAt I P.centre p, hyK, (extChartAt I P.centre).left_inv hps⟩

/-- The coordinate reading of a subordinate smooth weight is globally smooth, compactly
supported strictly inside the buffer, and its chart push is exactly the original weight. -/
theorem coordinateWeight_spec {n : WithTop ℕ∞} [IsManifold I n M]
    (P : Patch (M := M) I) {q : M → ℝ}
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPint : tsupport P.cutoff ⊆ interior P.buffer)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) n q)
    (hqsub : tsupport q ⊆ P.region) :
    ContDiff ℝ n (coordinateWeight I P q) ∧
      HasCompactSupport (coordinateWeight I P q) ∧
      tsupport (coordinateWeight I P q) ⊆ interior P.buffer ∧
      ChartPush.chartPush I P.centre (coordinateWeight I P q) = q := by
  have hzero := weight_eq_zero_off_chartPiece I P hqsub
  have hts : tsupport (coordinateWeight I P q) ⊆ tsupport P.cutoff := by
    exact closure_mono (coordinate_support_subset_cutoff_support I P hqsub)
  refine ⟨contDiff_chartRep_of_compactSupport I P.centre P.compact_buffer hPU hq hzero,
    hasCompactSupport_chartRep I P.centre P.compact_buffer hPU hzero,
    hts.trans hPint, ?_⟩
  funext p
  by_cases hps : p ∈ (chartAt H P.centre).source
  · have hpt : extChartAt I P.centre p ∈ (extChartAt I P.centre).target :=
      (extChartAt I P.centre).map_source (by simpa only [extChartAt_source] using hps)
    by_cases hpint' : p ∈ I.interior M
    · have hyU : extChartAt I P.centre p ∈ chartU I P.centre :=
        (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I P.centre p
          (by simpa only [extChartAt_source] using hps)).mpr hpint'
      rw [ChartPush.chartPush_eq_of_mem I P.centre _ hps, coordinateWeight,
        ChartBridge.chartRep_eq_of_mem' I P.centre q hyU,
        (extChartAt I P.centre).left_inv (by simpa only [extChartAt_source] using hps)]
    · rw [ChartPush.chartPush_eq_of_mem I P.centre _ hps, coordinateWeight,
        ChartBridge.chartRep_eq_zero_of_notMem I P.centre q (fun hyU ↦ hpint'
          ((BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I P.centre p
            (by simpa only [extChartAt_source] using hps)).mp hyU))]
      apply Eq.symm
      apply image_eq_zero_of_notMem_tsupport
      intro hqt
      exact hpint' (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I P.centre p
        (by simpa only [extChartAt_source] using hps) |>.mp
          (hPU (P.support_range ⟨
            subset_tsupport P.cutoff (by
              change P.cutoff (extChartAt I P.centre p) ≠ 0
              have hone := P.one_on_region (hqsub hqt)
              rw [Patch.physical, ChartPush.chartPush_eq_of_mem I P.centre P.cutoff hps] at hone
              rw [hone]
              exact (one_ne_zero : (1 : ℝ) ≠ 0)),
            extChartAt_target_subset_range P.centre hpt⟩)))
  · rw [ChartPush.chartPush_eq_zero I P.centre _ hps]
    apply Eq.symm
    apply image_eq_zero_of_notMem_tsupport
    intro hqt
    exact hps (by simpa only [extChartAt_source] using P.region_subset_source (hqsub hqt))

section FinitePartition

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Every compact interior set has a finite physical partition whose weights admit strict-buffer
Euclidean representatives.  Each representative pushes back to its original weight, so the
pushed representatives still sum exactly to one on the compact set. -/
theorem exists_coordinate_partition
    (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    {S : Set M} (hS : IsCompact S) (hSint : S ⊆ I.interior M) :
    ∃ N : ℕ, ∃ index : Fin N → ℕ, ∃ P : Fin N → Patch (M := M) I,
      ∃ Q : SmoothPartitionOfUnity (Fin N) I M S, ∃ W : Fin N → E → ℝ,
        (∀ i, (P i).centre = C.centres (index i)) ∧
        (∀ i, ContDiff ℝ ∞ (W i) ∧ HasCompactSupport (W i) ∧
          tsupport (W i) ⊆ interior (P i).buffer ∧
          ChartPush.chartPush I (P i).centre (W i) = Q i) ∧
        ∀ p ∈ S, ∑ i, ChartPush.chartPush I (P i).centre (W i) p = 1 := by
  classical
  obtain ⟨N, index, P, Q, hP, hsub, _⟩ :=
    FullChartInteriorCompactCover.exists_partition I C hS hSint
  let W : Fin N → E → ℝ := fun i ↦ coordinateWeight I (P i) (Q i)
  refine ⟨N, index, P, Q, W, fun i ↦ (hP i).1, ?_, ?_⟩
  · intro i
    have hs := coordinateWeight_spec I (P i) (hP i).2.1 (hP i).2.2
      (Q i).contMDiff (hsub i)
    simpa only [W] using hs
  · intro p hp
    have hsum : ∑ i, Q i p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using Q.sum_eq_one hp
    have hpush (i : Fin N) :
        ChartPush.chartPush I (P i).centre (coordinateWeight I (P i) (Q i)) = Q i :=
      (coordinateWeight_spec I (P i) (hP i).2.1 (hP i).2.2
        (Q i).contMDiff (hsub i)).2.2.2
    calc
      ∑ i, ChartPush.chartPush I (P i).centre (W i) p = ∑ i, Q i p := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrFun (hpush i) p
      _ = 1 := hsum

end FinitePartition

end SteklovLean.FullChartInteriorPartitionCoordinates

section AxiomCheck

/-- info: 'SteklovLean.FullChartInteriorPartitionCoordinates.weight_eq_zero_off_chartPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPartitionCoordinates.weight_eq_zero_off_chartPiece

/-- info: 'SteklovLean.FullChartInteriorPartitionCoordinates.coordinateWeight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPartitionCoordinates.coordinateWeight_spec

/-- info: 'SteklovLean.FullChartInteriorPartitionCoordinates.exists_coordinate_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPartitionCoordinates.exists_coordinate_partition

end AxiomCheck
