module

public import SteklovLean.HalfSpaceFirstApproxDifference
public import SteklovLean.RobinBoundaryMassEstimate
public import SteklovLean.RobinWeakDifferenceEquation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.RobinBulkBoundaryEstimate
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
open HalfSpaceWithinGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- Simultaneous control of bulk first-jet differences and boundary trace
differences. The load-difference term is retained explicitly: this statement
alone asserts neither a uniform load bound nor H2/H1 regularity. -/
def Bound (η : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (u r : ℝ → ℝ) (κ β L N a : ℝ) : Prop :=
  κ^2 * (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) +
    κ*β/2 * (∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference u a t)^2) ≤
      N * (∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
      2*κ * ((L^2/(2*β)) * (∫ t, (η (boundaryPoint t) * u t)^2) +
        β⁻¹ * (∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference r a t)^2))

/-- Combine the actual bulk comparison and Robin balance. The scalar
difference remainder is bounded by the SAME first-order approximation, so
every coefficient in the resulting estimate is independent of the step. -/
theorem from_balance (A : Fin 2 → CoordinatePlane → ℝ) (m u b r : ℝ → ℝ)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    {V : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    (S : HalfSpaceWeakFirstApprox.Approx V J)
    (hm : MemLp m 2 volume) (hu : MemLp u 2 volume) (hr : MemLp r 2 volume)
    (κ β L B C D a : ℝ) (hκ : 0 < κ) (hβ : 0 < β) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hread : ∀ t, η (boundaryPoint t) ≠ 0 →
      m t = b t * u t ∧ m (t + a) = b (t + a) * u (t + a))
    (hpos : ∀ t, η (boundaryPoint t) ≠ 0 → β ≤ b (t + a))
    (hcomm : ∀ t, η (boundaryPoint t) ≠ 0 →
      |BoundaryLineDifference.difference b a t| ≤ L)
    (hbulk : κ^2 * (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤
      2*κ * (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x *
        ((η x)^2*difference (J i) a x +
          fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)*difference V a x)) +
      B*(∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
      C*D*(∫ x in upperHalfPlane, (difference V a x)^2))
    (hbalance : (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x *
        ((η x)^2*difference (J i) a x +
          fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)*difference V a x)) +
      (∫ t, BoundaryLineDifference.difference m a t *
        ((η (boundaryPoint t))^2 * BoundaryLineDifference.difference u a t)) =
      ∫ t, BoundaryLineDifference.difference r a t *
        ((η (boundaryPoint t))^2 * BoundaryLineDifference.difference u a t)) :
    Bound η J u r κ β L (B + C*D) a := by
  have hb := RobinBoundaryMassEstimate.energy_bound m u b (fun t ↦ η (boundaryPoint t)) r
    hm hu (memLp_boundary hη.continuous.continuousOn hc ⊤) hr β L a _ hβ hL
    hread hpos hcomm hbalance
  have hs := (HalfSpaceFirstApproxDifference.integral_sq S a).2
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*κ by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg hC hD)
  unfold Bound
  nlinarith only [hbulk, hb', hs']

end SteklovLean.RobinBulkBoundaryEstimate

/-- info: 'SteklovLean.RobinBulkBoundaryEstimate.Bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBulkBoundaryEstimate.Bound

/-- info: 'SteklovLean.RobinBulkBoundaryEstimate.from_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBulkBoundaryEstimate.from_balance
