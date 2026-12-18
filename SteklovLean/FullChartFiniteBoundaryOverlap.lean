module

public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

/-!
# Compact overlaps of the constructed physical boundary patches

The physical overlap is the intersection of the actual compact cores with
the manifold boundary. Its image in the first boundary parameter is compact,
lies in the genuine chart overlap, and has both cutoffs equal to one nearby.
-/

noncomputable section

open Manifold Set Function Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartFiniteBoundaryOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryTransition
open FullChartBoundaryParameter FullChartBoundaryPullbackApprox FullChartAffineWeakJet
open AffineHaarWeakTransport HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

/-- The actual physical boundary portion shared by both compact cores. -/
def physicalOverlap : Set M := P.core ∩ Q.core ∩ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M

/-- Read the shared physical set in the first patch's true boundary parameter. -/
def parameters : Set ℝ :=
  boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' physicalOverlap e C P Q

theorem isCompact_physicalOverlap [T2Space M] : IsCompact (physicalOverlap e C P Q) :=
  (P.compact_core.inter_right Q.compact_core.isClosed).inter_right
    (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp))

/-- Compactness is obtained by the actual continuous chart reading on the
compact cores, without asserting compactness of an arbitrary preimage. -/
theorem isCompact_parameters [T2Space M] : IsCompact (parameters e C P Q) := by
  have hc : ContinuousOn (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex))
      (physicalOverlap e C P Q) :=
    (continuousOn_extChartAt _).mono (fun _ hp ↦ P.core_subset_source hp.1.1)
  exact (isCompact_physicalOverlap e C P Q).image_of_continuousOn
    (((continuous_apply 1).comp_continuousOn ((coordinateFrame e).continuous.comp_continuousOn hc)).sub
      continuousOn_const)

/-- Every selected compact parameter represents a real point of both chart sources. -/
theorem parameters_subset_overlap : parameters e C P Q ⊆
    overlap e P.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) := by
  rintro _ ⟨p, hp, rfl⟩
  have hps : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using P.core_subset_source hp.1.1
  have hqs : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres Q.chartIndex)).source := by
    simpa only [extChartAt_source] using Q.core_subset_source hp.1.2
  refine ⟨boundaryCoordinate_mem_domain e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier hps hp.2, ?_⟩
  change physicalPoint e P.modelPoint (C.centres P.chartIndex)
    (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres Q.chartIndex)).source
  rw [physicalPoint_boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier hps hp.2]
  exact hqs

/-- Both constructed ambient cutoffs equal one near their literal readings
at every compact overlap parameter, including the full centered plane change. -/
theorem cutoffs_one_on_parameters {t : ℝ} (ht : t ∈ parameters e C P Q) :
    (P.cutoff =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm
      (boundaryPoint t))] 1) ∧
    (Q.cutoff =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e Q.modelPoint)).symm
      (planeTransition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex)
        (boundaryPoint t)))] 1) := by
  obtain ⟨p, hp, rfl⟩ := ht
  have hpS := P.core_subset_source hp.1.1
  have hps : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using hpS
  have hsource : (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm
      (boundaryPoint (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p)) =
        extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex) p := by
    rw [← linePoint_eq_inverse_affine]
    exact linePoint_tangential_coordinate e P.modelPoint _ P.modelPoint_mem_frontier
      (coordinates_mem_model_boundary e (C.centres P.chartIndex) hps hp.2)
  constructor
  · rw [hsource]
    exact P.cutoff_one_on_core p hp.1.1
  · simp only [planeTransition, Homeomorph.symm_apply_apply, hsource,
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex)).left_inv hpS]
    exact Q.cutoff_one_on_core p hp.1.2

end SteklovLean.FullChartFiniteBoundaryOverlap

section AxiomCheck

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.physicalOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.physicalOverlap

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.parameters

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.isCompact_physicalOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.isCompact_physicalOverlap

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.isCompact_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.isCompact_parameters

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.parameters_subset_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.parameters_subset_overlap

/-- info: 'SteklovLean.FullChartFiniteBoundaryOverlap.cutoffs_one_on_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryOverlap.cutoffs_one_on_parameters

end AxiomCheck
