module

public import SteklovLean.FullChartBoundaryCutoff
public import SteklovLean.ChartOverlap
public import SteklovLean.FullChartCompactPartition
public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.FullChartFinitePatchAdapter

@[expose] public section

/-!
# One ambient plateau around a compact relative full-chart buffer

A compact subset of an extended-chart target, including points on the model
boundary, admits one ambient smooth cutoff equal to one near the whole set.
Only the part of its support in the model range is required to stay in the
chart target.  A slightly larger compact relative buffer also puts the
interior part of the support in the interior of that buffer.
-/

noncomputable section

open Manifold Set Filter Function Metric
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartCompactBufferPlateau

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- A compact set whose every point has the same relative neighborhood
`U` in the closed model range admits one ambient open neighborhood whose
model-range part stays in `U`.  This is the local form of the compact target
buffer construction. -/
theorem exists_ambient_open_of_compact_nhdsWithin
    {K U : Set E} (hK : IsCompact K)
    (hKU : ∀ x ∈ K, U ∈ 𝓝[range I] x) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ∩ range I ⊆ U := by
  choose V hVn hVr using fun z : K ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hKU z z.property)
  choose O hOV hOo hzO using fun z : K ↦ _root_.mem_nhds_iff.mp (hVn z)
  let A : Set E := ⋃ z : K, O z
  refine ⟨A, isOpen_iUnion fun z ↦ hOo z, ?_, ?_⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  · rintro y ⟨hyA, hyR⟩
    obtain ⟨z, hyz⟩ := mem_iUnion.mp hyA
    exact hVr z ⟨hOV z hyz, hyR⟩

/-- A compact relative target set has an ambient open neighborhood whose
intersection with the model range still lies in the target. -/
theorem exists_ambient_open_of_compact_subset_target (c : M)
    {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧
      O ∩ range I ⊆ (extChartAt I c).target := by
  choose V hVn hVr using fun z : K ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (extChartAt_target_mem_nhdsWithin_of_mem (hKT z.property))
  choose O hOV hOo hzO using fun z : K ↦ _root_.mem_nhds_iff.mp (hVn z)
  let U : Set E := ⋃ z : K, O z
  refine ⟨U, isOpen_iUnion fun z ↦ hOo z, ?_, ?_⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  · rintro y ⟨hyU, hyR⟩
    obtain ⟨z, hyz⟩ := mem_iUnion.mp hyU
    exact hVr z ⟨hOV z hyz, hyR⟩

/-- One smooth ambient cutoff is one near an entire compact relative
buffer and has both of the support conditions required by a full-chart
physical plateau. -/
theorem exists_cutoff_one_near_compact_buffer (c : M)
    {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    ∃ (L : Set E) (χ : E → ℝ),
      IsCompact L ∧ L ⊆ (extChartAt I c).target ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      tsupport χ ∩ range I ⊆ L ∧
      tsupport χ ∩ interior (range I) ⊆ interior L := by
  obtain ⟨O, hO, hKO, hOR⟩ :=
    exists_ambient_open_of_compact_subset_target I c hK hKT
  obtain ⟨χ, hχ, hχc, hχO, hχone, hχK⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open hK hO hKO
  obtain ⟨B, hBc, hBclosed, hχB, hBO⟩ :=
    exists_compact_closed_between hχc hO hχO
  let L : Set E := B ∩ range I
  have hLc : IsCompact L := hBc.inter_right I.isClosed_range
  have hLT : L ⊆ (extChartAt I c).target := by
    exact fun y hy ↦ hOR ⟨hBO hy.1, hy.2⟩
  refine ⟨L, χ, hLc, hLT, hχ, hχc, hχone, ?_, ?_⟩
  · intro y hy
    exact ⟨interior_subset (hχB hy.1), hy.2⟩
  · intro y hy
    rw [interior_inter]
    exact ⟨hχB hy.1, hy.2⟩

section GenericPatch

variable [T2Space M] [IsManifold I ∞ M]

/-- Every compact-partition patch admits a second physical plateau containing the whole inverse
chart image of its buffer.  The construction is independent of whether the original patch was
chosen near the manifold boundary or in its interior. -/
theorem exists_compactPartitionPatch_plateau_buffer_generic
    (P : FullChartCompactPartition.Patch (M := M) I) :
    ∃ R : FullChartCompactPartition.Patch (M := M) I,
      R.centre = P.centre ∧
      ∀ p ∈ (extChartAt I P.centre).source,
        extChartAt I P.centre p ∈ P.buffer → p ∈ R.region := by
  obtain ⟨L, χ, hLc, hLT, hχ, _hχc, hχone, hχR, hχI⟩ :=
    exists_cutoff_one_near_compact_buffer I P.centre P.compact_buffer P.buffer_subset
  let R : FullChartCompactPartition.Patch (M := M) I :=
    ⟨P.centre, L, hLc, hLT, χ, hχ, hχR, hχI⟩
  refine ⟨R, rfl, ?_⟩
  intro p hp hy
  apply mem_interior_iff_mem_nhds.mpr
  have hχat : χ =ᶠ[𝓝 (extChartAt I P.centre p)] 1 :=
    eventually_nhdsSet_iff_forall.mp hχone (extChartAt I P.centre p) hy
  have hpchart : p ∈ (chartAt H P.centre).source := by
    simpa only [extChartAt_source] using hp
  have hχcoord : χ ∘ extChartAt I P.centre =ᶠ[𝓝 p] 1 :=
    hχat.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hpchart).continuousAt)
  exact (FullChartCompactPush.push_eventually_eq I P.centre (w := χ) hpchart).trans hχcoord

/-- The enlarged plateau may be returned together with the canonical compact physical image of
the original buffer.  This image lies in the manifold interior and contains the support of every
chart push whose ambient support lies in the original buffer. -/
theorem exists_plateau_and_physicalBuffer
    (P : FullChartCompactPartition.Patch (M := M) I)
    (hPU : P.buffer ⊆ ClosableManifold.chartU I P.centre) :
    ∃ R : FullChartCompactPartition.Patch (M := M) I, ∃ D : Set M,
      R.centre = P.centre ∧ IsCompact D ∧ D ⊆ R.region ∧
        D ⊆ I.interior M ∧
        ∀ {w : E → ℝ}, tsupport w ⊆ P.buffer →
          tsupport (ChartPush.chartPush I P.centre w) ⊆ D := by
  obtain ⟨R, hRc, hplateau⟩ :=
    exists_compactPartitionPatch_plateau_buffer_generic I P
  let D : Set M := (extChartAt I P.centre).symm '' P.buffer
  have hDc : IsCompact D := P.compact_buffer.image_of_continuousOn
    ((continuousOn_extChartAt_symm P.centre).mono P.buffer_subset)
  have hDR : D ⊆ R.region := by
    rintro p ⟨y, hy, rfl⟩
    apply hplateau
    · exact (extChartAt I P.centre).map_target (P.buffer_subset hy)
    · rw [(extChartAt I P.centre).right_inv (P.buffer_subset hy)]
      exact hy
  have hDi : D ⊆ I.interior M := by
    rintro p ⟨y, hy, rfl⟩
    have hys := (extChartAt I P.centre).map_target (P.buffer_subset hy)
    apply (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I P.centre _ hys).mp
    rw [(extChartAt I P.centre).right_inv (P.buffer_subset hy)]
    exact hPU hy
  refine ⟨R, D, hRc, hDc, hDR, hDi, ?_⟩
  intro w hw
  exact FullChartCompactPush.tsupport_push_subset I P.centre P.compact_buffer
    P.buffer_subset (fun y hy ↦ hw hy.1)

/-- The same enlarged physical buffer also records directly that the enlarged coordinate cutoff
has germ one at every point of the original coordinate buffer. -/
theorem exists_plateau_physicalBuffer_coordinate_one
    (P : FullChartCompactPartition.Patch (M := M) I)
    (hPU : P.buffer ⊆ ClosableManifold.chartU I P.centre) :
    ∃ R : FullChartCompactPartition.Patch (M := M) I, ∃ D : Set M,
      R.centre = P.centre ∧ IsCompact D ∧ D ⊆ R.region ∧
        D ⊆ I.interior M ∧
        P.buffer ⊆ interior R.buffer ∧
        R.buffer ⊆ ClosableManifold.chartU I R.centre ∧
        (∀ {w : E → ℝ}, tsupport w ⊆ P.buffer →
          tsupport (ChartPush.chartPush I P.centre w) ⊆ D) ∧
        ∀ z ∈ P.buffer, R.cutoff =ᶠ[𝓝 z] 1 := by
  obtain ⟨χ, hχ, hχc, hχU, hχone, _hχK⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open P.compact_buffer
      (ChartBridge.isOpen_chartU' I P.centre) hPU
  obtain ⟨L, hLc, hχL, hLU⟩ := exists_compact_between hχc
    (ChartBridge.isOpen_chartU' I P.centre) hχU
  have hLT : L ⊆ (extChartAt I P.centre).target :=
    hLU.trans (ChartBridge.chartU_subset_target'' I P.centre)
  have hχR : tsupport χ ∩ range I ⊆ L := fun _ hy ↦ interior_subset (hχL hy.1)
  have hχI : tsupport χ ∩ interior (range I) ⊆ interior L := fun _ hy ↦ hχL hy.1
  let R : FullChartCompactPartition.Patch (M := M) I :=
    ⟨P.centre, L, hLc, hLT, χ, hχ, hχR, hχI⟩
  let D : Set M := (extChartAt I P.centre).symm '' P.buffer
  have hDc : IsCompact D := P.compact_buffer.image_of_continuousOn
    ((continuousOn_extChartAt_symm P.centre).mono P.buffer_subset)
  have hDR : D ⊆ R.region := by
    rintro p ⟨y, hy, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hys := (extChartAt I P.centre).map_target (P.buffer_subset hy)
    have hpchart : (extChartAt I P.centre).symm y ∈ (chartAt H P.centre).source := by
      simpa only [extChartAt_source] using hys
    have hχat : χ =ᶠ[𝓝 (extChartAt I P.centre ((extChartAt I P.centre).symm y))] 1 :=
      eventually_nhdsSet_iff_forall.mp hχone _ (by
        rw [(extChartAt I P.centre).right_inv (P.buffer_subset hy)]
        exact hy)
    have hχcoord : χ ∘ extChartAt I P.centre =ᶠ[𝓝 ((extChartAt I P.centre).symm y)] 1 :=
      hχat.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hpchart).continuousAt)
    exact (FullChartCompactPush.push_eventually_eq I P.centre (w := χ)
      hpchart).trans hχcoord
  have hDi : D ⊆ I.interior M := by
    rintro p ⟨y, hy, rfl⟩
    have hys := (extChartAt I P.centre).map_target (P.buffer_subset hy)
    apply (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I P.centre _ hys).mp
    rw [(extChartAt I P.centre).right_inv (P.buffer_subset hy)]
    exact hPU hy
  have hsupp : ∀ {w : E → ℝ}, tsupport w ⊆ P.buffer →
      tsupport (ChartPush.chartPush I P.centre w) ⊆ D := by
    intro w hw
    exact FullChartCompactPush.tsupport_push_subset I P.centre P.compact_buffer
      P.buffer_subset (fun y hy ↦ hw hy.1)
  have hPL : P.buffer ⊆ interior L := by
    intro z hz
    apply hχL
    apply subset_tsupport
    have hχz : χ z = 1 :=
      (eventually_nhdsSet_iff_forall.mp hχone z hz).self_of_nhds
    change χ z ≠ 0
    rw [hχz]
    exact one_ne_zero
  refine ⟨R, D, rfl, hDc, hDR, hDi, hPL, ?_, hsupp, ?_⟩
  · exact hLU
  intro z hz
  exact eventually_nhdsSet_iff_forall.mp hχone z hz


end GenericPatch

section Patch

variable [T2Space M] [IsManifold I ∞ M]
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)

/-- Every finite-cover boundary patch admits a second compact physical
plateau containing the entire inverse image of its original buffer.  This
is the uniform physical domain needed to estimate all cutoff approximants
from that patch with one chart constant. -/
theorem exists_compactPartitionPatch_plateau_buffer
    (P : FullChartFiniteBoundaryCover.Patch I C) :
    ∃ R : FullChartCompactPartition.Patch (M := M) I,
      R.centre = C.centres P.chartIndex ∧
      ∀ p ∈ (extChartAt I (C.centres P.chartIndex)).source,
        extChartAt I (C.centres P.chartIndex) p ∈ P.buffer →
          p ∈ R.region := by
  let c := C.centres P.chartIndex
  obtain ⟨L, χ, hLc, hLT, hχ, hχc, hχone, hχR, hχI⟩ :=
    exists_cutoff_one_near_compact_buffer I c P.compact_buffer
      P.buffer_subset_target
  let R : FullChartCompactPartition.Patch (M := M) I :=
    ⟨c, L, hLc, hLT, χ, hχ, hχR, hχI⟩
  refine ⟨R, rfl, ?_⟩
  intro p hp hy
  apply mem_interior_iff_mem_nhds.mpr
  have hχat : χ =ᶠ[𝓝 (extChartAt I c p)] 1 :=
    eventually_nhdsSet_iff_forall.mp hχone (extChartAt I c p) hy
  have hpchart : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using hp
  have hχcoord : χ ∘ extChartAt I c =ᶠ[𝓝 p] 1 :=
    hχat.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hpchart).continuousAt)
  have hpush := FullChartCompactPush.push_eventually_eq I c (w := χ)
    hpchart
  exact hpush.trans hχcoord

/-- A finite-cover patch can be enlarged so that its literal compact-patch
adapter is one on the whole physical preimage of the old buffer.  Hence the
physical estimate and the smooth coordinate-jet identification use exactly
the same stored cutoff, including all dependent proof fields. -/
theorem exists_matching_plateau_patches
    (P : FullChartFiniteBoundaryCover.Patch I C) :
    ∃ S : FullChartFiniteBoundaryCover.Patch I C,
      S.chartIndex = P.chartIndex ∧ S.anchor = P.anchor ∧
      (∀ p ∈ (extChartAt I (C.centres P.chartIndex)).source,
        extChartAt I (C.centres P.chartIndex) p ∈ P.buffer →
          p ∈ (FullChartFinitePatchAdapter.asCompactPatch I C S).region) := by
  let c := C.centres P.chartIndex
  obtain ⟨L, χ, hLc, hLT, hχ, hχc, hχone, hχR, hχI⟩ :=
    exists_cutoff_one_near_compact_buffer I c P.compact_buffer
      P.buffer_subset_target
  have hone : ∀ p ∈ P.core,
      χ =ᶠ[𝓝 (extChartAt I c p)] 1 := by
    intro p hp
    exact eventually_nhdsSet_iff_forall.mp hχone _
      (P.model_image_core_subset_buffer ⟨p, hp, rfl⟩)
  let S : FullChartFiniteBoundaryCover.Patch I C :=
    { chartIndex := P.chartIndex
      anchor := P.anchor
      buffer := L
      compact_buffer := hLc
      buffer_subset_target := hLT
      cutoff := χ
      smooth_cutoff := hχ
      compact_cutoff := hχc
      support_range := hχR
      support_interior := hχI
      region := P.region
      core := P.core
      open_region := P.open_region
      compact_core := P.compact_core
      anchor_mem_region := P.anchor_mem_region
      region_subset_core := P.region_subset_core
      core_subset_source := P.core_subset_source
      cutoff_one_on_core := hone }
  refine ⟨S, rfl, rfl, ?_⟩
  intro p hp hy
  apply mem_interior_iff_mem_nhds.mpr
  have hχat : χ =ᶠ[𝓝 (extChartAt I c p)] 1 :=
    eventually_nhdsSet_iff_forall.mp hχone _ hy
  have hpchart : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using hp
  have hχcoord : χ ∘ extChartAt I c =ᶠ[𝓝 p] 1 :=
    hχat.comp_tendsto ((contMDiffAt_extChartAt' (n := ∞) hpchart).continuousAt)
  exact (FullChartCompactPush.push_eventually_eq I c (w := χ) hpchart).trans hχcoord

end Patch

end SteklovLean.FullChartCompactBufferPlateau

section AxiomCheck

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_ambient_open_of_compact_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_ambient_open_of_compact_nhdsWithin

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_ambient_open_of_compact_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_ambient_open_of_compact_subset_target

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_cutoff_one_near_compact_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_cutoff_one_near_compact_buffer

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_compactPartitionPatch_plateau_buffer_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_compactPartitionPatch_plateau_buffer_generic

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_plateau_and_physicalBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_plateau_and_physicalBuffer

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_plateau_physicalBuffer_coordinate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_plateau_physicalBuffer_coordinate_one

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_compactPartitionPatch_plateau_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_compactPartitionPatch_plateau_buffer

/-- info: 'SteklovLean.FullChartCompactBufferPlateau.exists_matching_plateau_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBufferPlateau.exists_matching_plateau_patches

end AxiomCheck
