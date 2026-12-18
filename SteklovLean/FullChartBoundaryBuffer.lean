module

public import SteklovLean.FullChartBoundaryParameter

@[expose] public section

/-!
# The compact physical boundary portion of a chart buffer

The preimage of the actual compact model buffer on the boundary line is
compact: the tangential coordinate is an explicit continuous left inverse
of the line. Its parameters remain in the actual inverse-chart domain.
-/

noncomputable section

open Set Manifold
open scoped Manifold Topology

namespace SteklovLean.FullChartBoundaryBuffer

open FullChartAffineWeakJet FullChartBoundaryParameter HalfSpaceW22SeamClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- The actual part of the boundary parameter line in the compact model buffer. -/
def boundaryParameters (K : Set E) : Set ℝ := (linePoint e z) ⁻¹' K

theorem tangential_coordinate_linePoint (t : ℝ) :
    coordinateFrame e (linePoint e z t) 1 - coordinateFrame e z 1 = t := by
  simp [linePoint, coordinateFrame_basis, coordinateAxis_apply]

/-- Compactness follows from the continuous tangential coordinate,
not from a general false claim that continuous preimages preserve compactness. -/
theorem isCompact_boundaryParameters {K : Set E} (hK : IsCompact K) :
    IsCompact (boundaryParameters e z K) := by
  have hclosed : IsClosed (boundaryParameters e z K) :=
    hK.isClosed.preimage (contDiff_linePoint e z).continuous
  have hcompact : IsCompact ((fun y : E ↦ coordinateFrame e y 1 - coordinateFrame e z 1) '' K) :=
    hK.image (((continuous_apply 1).comp (coordinateFrame e).continuous).sub continuous_const)
  apply hcompact.of_isClosed_subset hclosed
  intro t ht
  exact ⟨linePoint e z t, ht, tangential_coordinate_linePoint e z t⟩

theorem boundaryParameters_subset_domain
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (c : M) {K : Set E}
    (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    boundaryParameters e z K ⊆ parameterDomain e z c := fun _ ht ↦ hKT ht

theorem boundaryParameters_eq_inverse_affine (K : Set E) :
    boundaryParameters e z K =
      {t | (AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)).symm
        (boundaryPoint t) ∈ K} := by
  ext t
  change linePoint e z t ∈ K ↔ _
  rw [linePoint_eq_inverse_affine]
  rfl

end SteklovLean.FullChartBoundaryBuffer

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryBuffer.boundaryParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryBuffer.boundaryParameters

/-- info: 'SteklovLean.FullChartBoundaryBuffer.tangential_coordinate_linePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryBuffer.tangential_coordinate_linePoint

/-- info: 'SteklovLean.FullChartBoundaryBuffer.isCompact_boundaryParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryBuffer.isCompact_boundaryParameters

/-- info: 'SteklovLean.FullChartBoundaryBuffer.boundaryParameters_subset_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryBuffer.boundaryParameters_subset_domain

/-- info: 'SteklovLean.FullChartBoundaryBuffer.boundaryParameters_eq_inverse_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryBuffer.boundaryParameters_eq_inverse_affine

end AxiomCheck
