module

public import SteklovLean.FullChartCompactPartition
public import SteklovLean.BoundaryInteriorAtlas

@[expose] public section

/-!
# Interior compact covers subordinate to one countable full atlas

For a compact subset of the manifold interior, this module chooses finitely many centres from the
fixed `CountableChartCover` and constructs ambient smooth cutoffs whose entire support lies in the
interior of a compact target buffer.  These are exactly the geometric inputs required by
`FullChartInteriorH2Rellich`.
-/

noncomputable section

open Bundle Manifold Set Filter Metric Function
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartInteriorCompactCover

open BoundaryInteriorAtlas FullChartCompactPartition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (C : CountableChartCover (M := M) I)

/-- In a fixed interior chart, the compact buffer and its cutoff can be chosen below any
prescribed positive radius. -/
theorem exists_patch_at_chart_with_radius
    {p c : M} (hp : p ∈ I.interior M)
    (hpc : p ∈ (chartAt H c).source) (R : ℝ) (hR : 0 < R) :
    let z := extChartAt I c p
    ∃ r : ℝ, ∃ P : Patch (M := M) I,
      0 < r ∧ r ≤ R ∧ P.centre = c ∧ P.buffer = closedBall z r ∧
        P.buffer ⊆ ClosableManifold.chartU I c ∧
        tsupport P.cutoff ⊆ interior P.buffer ∧ p ∈ P.region := by
  intro z
  have hpc' : p ∈ (extChartAt I c).source := by
    simpa only [extChartAt_source] using hpc
  have hzU : z ∈ ClosableManifold.chartU I c :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c p hpc').mpr hp
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ClosableManifold.isOpen_chartU I c).mem_nhds hzU)
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrR : r ≤ R := (min_le_right _ _).trans (by linarith)
  have hsmall : closedBall z r ⊆ closedBall z r₀ :=
    closedBall_subset_closedBall (min_le_left _ _)
  let χ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let K : Set E := closedBall z r
  have hsupport : tsupport (χ : E → ℝ) ⊆ interior K := by
    intro y hy
    rw [χ.tsupport_eq] at hy
    apply mem_interior_iff_mem_nhds.mpr
    apply closedBall_mem_nhds_of_mem
    exact (closedBall_subset_ball (half_lt_self hr)) hy
  have hKU : K ⊆ ClosableManifold.chartU I c := hsmall.trans hball₀
  have hKT : K ⊆ (extChartAt I c).target :=
    hKU.trans (ClosableManifold.chartU_subset_target I c)
  let P : Patch (M := M) I :=
    { centre := c
      buffer := K
      compact_buffer := isCompact_closedBall z r
      buffer_subset := hKT
      cutoff := χ
      smooth_cutoff := χ.contDiff
      support_range := (inter_subset_left.trans hsupport).trans interior_subset
      support_interior := inter_subset_left.trans hsupport }
  refine ⟨r, P, hr, hrR, rfl, rfl, hKU, hsupport, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have he : (χ : E → ℝ) ∘ extChartAt I c =ᶠ[𝓝 p] 1 :=
    χ.eventuallyEq_one.comp_tendsto
      ((contMDiffAt_extChartAt' (n := ∞) hpc).continuousAt)
  exact (FullChartCompactPush.push_eventually_eq I c hpc).trans he

/-- At every physical interior point, one may choose a cutoff in a chart of the fixed countable
cover, with absolute compact support inside the target buffer. -/
theorem exists_patch_at {p : M} (hp : p ∈ I.interior M) :
    ∃ n : ℕ, ∃ P : Patch (M := M) I,
      P.centre = C.centres n ∧ P.buffer ⊆ ClosableManifold.chartU I P.centre ∧
        tsupport P.cutoff ⊆ interior P.buffer ∧ p ∈ P.region := by
  obtain ⟨n, hps⟩ := C.cover p
  let c := C.centres n
  let z := extChartAt I c p
  have hps' : p ∈ (chartAt H c).source := by
    simpa only [c, extChartAt_source] using hps
  have hzU : z ∈ ClosableManifold.chartU I c :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c p hps).mpr hp
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ClosableManifold.isOpen_chartU I c).mem_nhds hzU)
  let χ : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let K : Set E := closedBall z r
  have hsupport : tsupport (χ : E → ℝ) ⊆ interior K := by
    intro y hy
    rw [χ.tsupport_eq] at hy
    apply mem_interior_iff_mem_nhds.mpr
    apply closedBall_mem_nhds_of_mem
    exact (closedBall_subset_ball (half_lt_self hr)) hy
  have hKT : K ⊆ (extChartAt I c).target :=
    hball.trans (ClosableManifold.chartU_subset_target I c)
  let P : Patch (M := M) I :=
    { centre := c
      buffer := K
      compact_buffer := isCompact_closedBall z r
      buffer_subset := hKT
      cutoff := χ
      smooth_cutoff := χ.contDiff
      support_range := (inter_subset_left.trans hsupport).trans interior_subset
      support_interior := (inter_subset_left.trans hsupport) }
  refine ⟨n, P, rfl, hball, hsupport, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have he : (χ : E → ℝ) ∘ extChartAt I c =ᶠ[𝓝 p] 1 :=
    χ.eventuallyEq_one.comp_tendsto
      ((contMDiffAt_extChartAt' (n := ∞) hps').continuousAt)
  exact (FullChartCompactPush.push_eventually_eq I c hps').trans he

/-- A compact subset of the physical interior has a finite cover by such cutoffs, all using
centres of the fixed `CountableChartCover`. -/
theorem exists_finite_cover {S : Set M} (hS : IsCompact S) (hSint : S ⊆ I.interior M) :
    ∃ N : ℕ, ∃ index : Fin N → ℕ, ∃ P : Fin N → Patch (M := M) I,
      (∀ i, (P i).centre = C.centres (index i) ∧
        (P i).buffer ⊆ ClosableManifold.chartU I (P i).centre ∧
          tsupport (P i).cutoff ⊆ interior (P i).buffer) ∧
      ∀ p ∈ S, ∃ i, p ∈ (P i).region := by
  classical
  choose index P hcentre hbuffer hsupport hp using
    fun p : S ↦ exists_patch_at I C (hSint p.property)
  have hcover : S ⊆ ⋃ p : S, (P p).region := by
    intro p hpS
    exact mem_iUnion.mpr ⟨⟨p, hpS⟩, hp ⟨p, hpS⟩⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun p : S ↦ (P p).region)
    (fun p ↦ (P p).open_region) hcover
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i ↦ index (e.symm i).val,
    fun i ↦ P (e.symm i).val, ?_, ?_⟩
  · intro i
    exact ⟨hcentre (e.symm i).val, hbuffer (e.symm i).val, hsupport (e.symm i).val⟩
  · intro p hpS
    obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hpS)
    refine ⟨e ⟨q, hqs⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hpq

/-- A compact subset of the physical interior admits a finite smooth partition of unity whose
localizers use centres of the fixed countable atlas and whose entire coordinate supports stay in
interior target buffers.  Each partition weight has compact physical support inside the plateau
of the corresponding localizer. -/
theorem exists_partition {S : Set M} (hS : IsCompact S) (hSint : S ⊆ I.interior M) :
    ∃ N : ℕ, ∃ index : Fin N → ℕ, ∃ P : Fin N → Patch (M := M) I,
      ∃ Q : SmoothPartitionOfUnity (Fin N) I M S,
        (∀ i, (P i).centre = C.centres (index i) ∧
          (P i).buffer ⊆ ClosableManifold.chartU I (P i).centre ∧
            tsupport (P i).cutoff ⊆ interior (P i).buffer) ∧
        Q.IsSubordinate (fun i ↦ (P i).region) ∧
        ∀ i, HasCompactSupport (Q i) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨N, index, P, hP, hcover⟩ := exists_finite_cover I C hS hSint
  obtain ⟨Q, hQ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hS.isClosed
    (fun i ↦ (P i).region) (fun i ↦ (P i).open_region)
    (fun p hp ↦ mem_iUnion.mpr (hcover p hp))
  refine ⟨N, index, P, Q, hP, hQ, fun i ↦ ?_⟩
  exact (P i).compact.of_isClosed_subset (isClosed_tsupport _)
    ((hQ i).trans (P i).region_subset_support)

end SteklovLean.FullChartInteriorCompactCover

section AxiomCheck

/-- info: 'SteklovLean.FullChartInteriorCompactCover.exists_patch_at_chart_with_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorCompactCover.exists_patch_at_chart_with_radius

/-- info: 'SteklovLean.FullChartInteriorCompactCover.exists_patch_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorCompactCover.exists_patch_at

/-- info: 'SteklovLean.FullChartInteriorCompactCover.exists_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorCompactCover.exists_finite_cover

/-- info: 'SteklovLean.FullChartInteriorCompactCover.exists_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorCompactCover.exists_partition

end AxiomCheck
