module

public import SteklovLean.FullChartBoundaryNormalizedCoefficient
public import SteklovLean.FullChartBoundaryBuffer
public import SteklovLean.FullChartBoundaryTransition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.BoundaryPatchParameterSupport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryBuffer
open FullChartBoundaryNormalizedCoefficient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The compact physical boundary portion already supplied by the patch
buffer. No new boundary cover is chosen. -/
def boundaryPiece (P : Patch I C) : Set M :=
  physicalPoint e P.modelPoint (C.centres P.chartIndex) '' boundaryParameters e P.modelPoint P.buffer

omit [FiniteDimensional ℝ E] in
/-- The actual buffer produces a compact boundary piece in the valid chart,
and its boundary-coordinate image contains every buffer parameter. -/
theorem boundaryPiece_spec (P : Patch I C) :
    IsCompact (boundaryPiece e C P) ∧
    boundaryPiece e C P ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source ∧
    boundaryPiece e C P ⊆ (I).boundary M ∧
    boundaryParameters e P.modelPoint P.buffer ⊆
      boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' boundaryPiece e C P := by
  have hD := boundaryParameters_subset_domain e P.modelPoint (C.centres P.chartIndex) P.buffer_subset_target
  have hcont : ContinuousOn (physicalPoint e P.modelPoint (C.centres P.chartIndex))
      (boundaryParameters e P.modelPoint P.buffer) := fun t ht ↦
    (contMDiffAt_physicalPoint e P.modelPoint (C.centres P.chartIndex)
      P.modelPoint_mem_frontier (hD ht)).continuousAt.continuousWithinAt
  refine ⟨(isCompact_boundaryParameters e P.modelPoint P.compact_buffer).image_of_continuousOn hcont, ?_, ?_, ?_⟩
  · rintro p ⟨t, ht, rfl⟩
    exact physicalPoint_mem_source e P.modelPoint (C.centres P.chartIndex) (hD ht)
  · rintro p ⟨t, ht, rfl⟩
    exact physicalPoint_isBoundaryPoint e P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier (hD ht)
  · intro t ht
    exact ⟨_, ⟨t, ht, rfl⟩, boundaryCoordinate_physicalPoint e P.modelPoint (C.centres P.chartIndex) (hD ht)⟩

omit [FiniteDimensional ℝ E] in
/-- The unit plateau puts every inner boundary support point in the actual
compact buffer, hence in the physical parameter domain. -/
theorem support_boundary_mem_buffer (P : Patch I C) (a : CoordinatePlane → ℝ)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1)
    {t : ℝ} (ht : boundaryPoint t ∈ tsupport a) : t ∈ boundaryParameters e P.modelPoint P.buffer := by
  have hc := hplateau _ ht
  simp only [centeredChart, ← linePoint_eq_inverse_affine] at hc
  apply P.support_range
  exact ⟨subset_tsupport P.cutoff (by change P.cutoff _ ≠ 0; rw [hc]; norm_num),
    linePoint_mem_range e P.modelPoint P.modelPoint_mem_frontier t⟩

end SteklovLean.BoundaryPatchParameterSupport

/-- info: 'SteklovLean.BoundaryPatchParameterSupport.boundaryPiece_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPatchParameterSupport.boundaryPiece_spec

/-- info: 'SteklovLean.BoundaryPatchParameterSupport.support_boundary_mem_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPatchParameterSupport.support_boundary_mem_buffer
