module

public import SteklovLean.HalfSpaceEnergyLift

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryHalfBallShrink
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
variable (z : E)
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- True interior model points center into the open half-plane. -/
theorem center_interior (hz : z ∈ frontier (range I)) {y : E}
    (hy : y ∈ interior (range I)) : T y ∈ openUpperHalfPlane := by
  have hx : affine e.symm (-e.symm z) y ∈ {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0} := by
    rw [← centered_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)]
    exact ⟨y, hy, rfl⟩
  change 0 < (e.symm y) 0 + -(e.symm z) 0 at hx ⊢
  exact hx

/-- Halving the boundary radius puts every interior point of the closed
model compact inside the open weak-test region. -/
theorem interior_subset (hz : z ∈ frontier (range I)) {r : ℝ} (hr : 0 < r) :
    ((T).symm '' (Metric.closedBall (T z) (r/2) ∩ upperHalfPlane)) ∩ interior (range I) ⊆
      (T).symm '' (Metric.ball (T z) r ∩ openUpperHalfPlane) := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  refine ⟨x, ⟨?_, ?_⟩, rfl⟩
  · exact (Metric.mem_closedBall.mp hx.1).trans_lt (by linarith)
  · simpa only [Homeomorph.apply_symm_apply] using center_interior e z hz hy

end SteklovLean.BoundaryHalfBallShrink

/-- info: 'SteklovLean.BoundaryHalfBallShrink.center_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfBallShrink.center_interior

/-- info: 'SteklovLean.BoundaryHalfBallShrink.interior_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfBallShrink.interior_subset
