module

public import SteklovLean.PhysicalBoundaryZeroFace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-!
# Actual physical boundary inside every original half-space chart

For a smooth surface with boundary, a point in the source of any original
half-space chart lies on the physical boundary precisely when its chart
coordinate has zero normal component. This remains true after transporting
the model-with-corners by an arbitrary continuous linear equivalence. Thus
each physical boundary chart piece is homeomorphic to the matching open
piece of the real-line zero face. The local-to-global path-connectedness
transfer is proved in `PhysicalBoundaryLocallyPathConnected`.
-/

noncomputable section
set_option autoImplicit false
open Manifold Set
open scoped Manifold ContDiff

namespace SteklovLean.PhysicalBoundaryChartFace

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (frame : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

/-- Transporting the model vector space does not change which source
points are physical boundary points. -/
theorem boundary_transContinuousLinearEquiv :
    (((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M) =
      ((𝓡∂ 2).boundary M) := by
  ext x
  change (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv frame) x x ∈
    frontier (range ((𝓡∂ 2).transContinuousLinearEquiv frame))) ↔
    (extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2)))
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  have hfront : frontier (frame '' range (𝓡∂ 2)) =
      frame '' frontier (range (𝓡∂ 2)) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
      (frame.toHomeomorph.image_frontier (range (𝓡∂ 2))).symm
  rw [hfront]
  rw [show extChartAt ((𝓡∂ 2).transContinuousLinearEquiv frame) x x =
      frame (extChartAt (𝓡∂ 2) x x) from rfl]
  exact frame.injective.mem_set_image

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv frame) ∞ M]

/-- The physical boundary in any original chart is exactly the zero-normal
face of the half-space model, even for the transported model used by the
original exterior FBMS. -/
theorem boundary_iff_chart_zero (x p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    p ∈ ((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M ↔
      ((chartAt (EuclideanHalfSpace 2) x) p).1 0 = 0 := by
  let I := (𝓡∂ 2).transContinuousLinearEquiv frame
  have hInterior : interior (range I) = frame '' interior (range (𝓡∂ 2)) := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
      (frame.toHomeomorph.image_interior (range (𝓡∂ 2))).symm
  have hchart : I.IsInteriorPoint p ↔
      0 < ((chartAt (EuclideanHalfSpace 2) x) p).1 0 := by
    rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 2) x) hp]
    constructor
    · intro h
      have hh := (chartAt (EuclideanHalfSpace 2) x).interior_extend_target_subset_interior_range h
      rw [hInterior] at hh
      change frame ((𝓡∂ 2) ((chartAt (EuclideanHalfSpace 2) x) p)) ∈
        frame '' interior (range (𝓡∂ 2)) at hh
      have hh' : (𝓡∂ 2) ((chartAt (EuclideanHalfSpace 2) x) p) ∈
          interior (range (𝓡∂ 2)) :=
        frame.injective.mem_set_image.mp hh
      simpa only [interior_range_modelWithCornersEuclideanHalfSpace,
        Set.mem_ofPred_eq, modelWithCornersEuclideanHalfSpace_apply] using hh'
    · intro h
      apply (chartAt (EuclideanHalfSpace 2) x).mem_interior_extend_target
        ((chartAt (EuclideanHalfSpace 2) x).map_source hp)
      rw [hInterior]
      change frame ((𝓡∂ 2) ((chartAt (EuclideanHalfSpace 2) x) p)) ∈
        frame '' interior (range (𝓡∂ 2))
      apply frame.injective.mem_set_image.mpr
      simpa only [interior_range_modelWithCornersEuclideanHalfSpace,
        Set.mem_ofPred_eq, modelWithCornersEuclideanHalfSpace_apply] using h
  change I.IsBoundaryPoint p ↔ _
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint p, hchart]
  have hnonneg : 0 ≤ ((chartAt (EuclideanHalfSpace 2) x) p).1 0 :=
    ((chartAt (EuclideanHalfSpace 2) x) p).2
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt h) hnonneg
  · intro h
    simp [h]

/-- The original chart maps its physical boundary part onto precisely the
corresponding part of the zero face. -/
theorem chart_boundary_image (x : M) :
    (chartAt (EuclideanHalfSpace 2) x) ''
      (((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M ∩
        (chartAt (EuclideanHalfSpace 2) x).source) =
      {q : EuclideanHalfSpace 2 | q.1 0 = 0} ∩
        (chartAt (EuclideanHalfSpace 2) x).target := by
  ext q
  constructor
  · rintro ⟨p, ⟨hpBoundary, hpSource⟩, rfl⟩
    exact ⟨(boundary_iff_chart_zero frame x p hpSource).mp hpBoundary,
      (chartAt (EuclideanHalfSpace 2) x).map_source hpSource⟩
  · rintro ⟨hqZero, hqTarget⟩
    let p := (chartAt (EuclideanHalfSpace 2) x).symm q
    have hpSource : p ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
      (chartAt (EuclideanHalfSpace 2) x).map_target hqTarget
    have hchart : (chartAt (EuclideanHalfSpace 2) x) p = q :=
      (chartAt (EuclideanHalfSpace 2) x).right_inv hqTarget
    refine ⟨p, ⟨?_, hpSource⟩, hchart⟩
    exact (boundary_iff_chart_zero frame x p hpSource).mpr (hchart ▸ hqZero)

/-- A genuine homeomorphism between each original physical-boundary chart
piece and the matching open piece of the model zero face. -/
def boundaryChartHomeo (x : M) :
    ↥((((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M) ∩
      (chartAt (EuclideanHalfSpace 2) x).source) ≃ₜ
    ↥({q : EuclideanHalfSpace 2 | q.1 0 = 0} ∩
      (chartAt (EuclideanHalfSpace 2) x).target) :=
  (chartAt (EuclideanHalfSpace 2) x).homeomorphOfImageSubsetSource
    (fun _ hp => hp.2) (chart_boundary_image frame x)

end SteklovLean.PhysicalBoundaryChartFace

/-- info: 'SteklovLean.PhysicalBoundaryChartFace.boundary_transContinuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryChartFace.boundary_transContinuousLinearEquiv

/-- info: 'SteklovLean.PhysicalBoundaryChartFace.boundary_iff_chart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryChartFace.boundary_iff_chart_zero

/-- info: 'SteklovLean.PhysicalBoundaryChartFace.chart_boundary_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryChartFace.chart_boundary_image

/-- info: 'SteklovLean.PhysicalBoundaryChartFace.boundaryChartHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryChartFace.boundaryChartHomeo
