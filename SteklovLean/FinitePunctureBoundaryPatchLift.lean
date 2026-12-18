module

public import SteklovLean.FinitePunctureAtlasLift
public import SteklovLean.FinitePunctureBoundary
public import SteklovLean.FullChartFiniteBoundaryCover

@[expose] public section

/-! # Lift original compact boundary patches without changing coordinates -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Manifold Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureBoundaryPatchLift
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions FinitePunctureBoundary
open FinitePunctureOldChartGeometry FinitePunctureAtlasLift
variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (geom : StandingEndGeometry p R)
  (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
  (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
  (C : CountableChartCover (M := M) (𝓡∂ 2))

include hp hpInv in
/-- The original model cutoff, buffer and centre are retained. Only the
physical compact core and open patch are mapped into the filling. -/
theorem exists_patch :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    ∀ (D : CountableChartCover (M := Filling (M := M) (J := J)) (𝓡∂ 2))
      (index : ℕ → ℕ), (∀ n, D.centres (index n) = ofOriginal (C.centres n)) →
      ∀ P : Patch (𝓡∂ 2) C, ∃ Q : Patch (𝓡∂ 2) D,
        Q.chartIndex = index P.chartIndex ∧ Q.modelPoint = P.modelPoint ∧
        Q.region = ofOriginal '' P.region ∧ Q.core = ofOriginal '' P.core ∧
        Q.cutoff = P.cutoff ∧ Q.buffer = P.buffer := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  intro D index hindex P
  let Q : Patch (𝓡∂ 2) D :=
    { chartIndex := index P.chartIndex
      anchor := ⟨ofOriginal P.anchor.val,
        (ofOriginal_isBoundaryPoint_iff p R geom.radius_pos geom.target_eq
          geom.source_disjoint hp hpInv P.anchor.val).mpr P.anchor.property⟩
      buffer := P.buffer
      compact_buffer := P.compact_buffer
      buffer_subset_target := by
        rw [hindex, extChartAt_target_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint]
        exact P.buffer_subset_target
      cutoff := P.cutoff
      smooth_cutoff := P.smooth_cutoff
      compact_cutoff := P.compact_cutoff
      support_range := P.support_range
      support_interior := P.support_interior
      region := ofOriginal '' P.region
      core := ofOriginal '' P.core
      open_region := (isOpenEmbedding_ofOriginal p R geom.radius_pos geom.target_eq).isOpenMap _ P.open_region
      compact_core := P.compact_core.image (continuous_ofOriginal p R geom.radius_pos)
      anchor_mem_region := ⟨P.anchor.val, P.anchor_mem_region, rfl⟩
      region_subset_core := image_mono P.region_subset_core
      core_subset_source := by
        rw [hindex, source_ofOriginal p R geom]
        exact image_mono P.core_subset_source
      cutoff_one_on_core := by
        rintro q ⟨x, hx, rfl⟩
        rw [hindex, chart_apply_ofOriginal p R geom]
        exact P.cutoff_one_on_core x hx }
  refine ⟨Q, rfl, ?_, rfl, rfl, rfl, rfl⟩
  change extChartAt (𝓡∂ 2) (D.centres (index P.chartIndex)) (ofOriginal P.anchor.val) = _
  rw [hindex, chart_apply_ofOriginal p R geom]
  rfl

end SteklovLean.FinitePunctureBoundaryPatchLift

/-- info: 'SteklovLean.FinitePunctureBoundaryPatchLift.exists_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureBoundaryPatchLift.exists_patch
