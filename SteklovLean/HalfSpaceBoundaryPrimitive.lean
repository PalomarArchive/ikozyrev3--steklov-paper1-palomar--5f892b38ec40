module

public import SteklovLean.BoundaryFluxPlanarTransport

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided ImmersionCoordinates
open FullChartAffineWeakJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

def fromPair : Plane ≃L[ℝ] E := (BasisPairJacobian.toPair (halfSpaceBasis e)).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The planar normal coordinate is the original half-space normal coordinate. -/
theorem normal_coordinate (x : E) : ((fromPair e).symm x).1 = (e.symm x) 0 := by
  simp [fromPair, BasisPairJacobian.toPair_apply, halfSpaceBasis]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The transported basis is exactly the original half-space basis. -/
theorem basis_eq : BoundaryFluxPlanarTransport.basis (fromPair e) = halfSpaceBasis e := by
  apply DFunLike.ext
  intro i
  fin_cases i <;>
    simp [BoundaryFluxPlanarTransport.basis, fromPair, BasisPairJacobian.toPair_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The original model range becomes exactly the positive half-plane. -/
theorem preimage_range : (fromPair e) ⁻¹' range I = positive := by
  ext z
  have he : (e.symm (fromPair e z)) 0 = z.1 := by
    rw [← normal_coordinate e, ContinuousLinearEquiv.symm_apply_apply]
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  change (fromPair e z ∈ e '' range (𝓡∂ 2)) ↔ 0 ≤ z.1
  have hi : fromPair e z ∈ e '' range (𝓡∂ 2) ↔
      e.symm (fromPair e z) ∈ range (𝓡∂ 2) := by
    constructor
    · rintro ⟨y, hy, hye⟩
      rw [← hye, e.symm_apply_apply]
      exact hy
    · intro hy
      exact ⟨e.symm (fromPair e z), hy, e.apply_symm_apply _⟩
  rw [hi]
  rw [range_modelWithCornersEuclideanHalfSpace]
  change (0 ≤ (e.symm (fromPair e z)) 0) ↔ 0 ≤ z.1
  rw [he]

/-- The original boundary point and minimal immersion construct a C2
potential; neither a planar model condition nor a divergence equation is an input. -/
theorem exists_primitive (F : C2Immersion (M := M) I)
    (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (c : M) (hc : c ∈ (I).boundary M) (a : Fin 3) :
    ∃ r > 0, ∃ v : Plane → ℝ,
      ContDiffOn ℝ 2 v (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      ∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm (Basis.finTwoProd ℝ)
          (fun i y ↦ if i = 0 then (BoundaryFluxPlanarTransport.flux F (fromPair e) c a y).1
            else (BoundaryFluxPlanarTransport.flux F (fromPair e) c a y).2) z) z := by
  apply BoundaryFluxPlanarTransport.exists_boundary_primitive F (fromPair e) c
    (preimage_range e) _ hE hminimal a
  rw [normal_coordinate]
  exact coordinate_zero_of_model_boundary e (extChartAt I c c) hc

end SteklovLean.HalfSpaceBoundaryPrimitive

/-- info: 'SteklovLean.HalfSpaceBoundaryPrimitive.normal_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryPrimitive.normal_coordinate

/-- info: 'SteklovLean.HalfSpaceBoundaryPrimitive.basis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryPrimitive.basis_eq

/-- info: 'SteklovLean.HalfSpaceBoundaryPrimitive.preimage_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryPrimitive.preimage_range

/-- info: 'SteklovLean.HalfSpaceBoundaryPrimitive.exists_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryPrimitive.exists_primitive
