module

public import SteklovLean.RobinBulkBoundaryEstimate
public import SteklovLean.BoundaryLineLipschitzDifference

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators NNReal
namespace SteklovLean.RobinUniformDifferenceEnergy
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference HalfSpaceWithinGreen

/-- A genuine bound for both difference energies, with one constant before
all sufficiently small signed steps. No load difference remains on the right. -/
def UniformBound (η : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (u : ℝ → ℝ) (δ Q : ℝ) : Prop :=
  ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
    (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤ Q ∧
    (∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference u a t)^2) ≤ Q

/-- A Lipschitz bound on the actual localized load closes the remaining
term in the combined Robin estimate. Positivity controls the bulk and
boundary energies separately, uniformly in the difference step. -/
theorem of_lipschitz_load (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : Fin 2 → CoordinatePlane → ℝ) (u r : ℝ → ℝ)
    (δ κ β L N : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    {Lr : ℝ≥0} (hr : LipschitzWith Lr r)
    (hb : ∀ a : ℝ, ‖boundaryPoint a‖ < δ → RobinBulkBoundaryEstimate.Bound η J u r κ β L N a) :
    ∃ Q : ℝ, 0 < Q ∧ UniformBound η J u δ Q := by
  let H := N * (∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
    2*κ * ((L^2/(2*β)) * (∫ t, (η (boundaryPoint t) * u t)^2) +
      β⁻¹ * ((Lr : ℝ)^2 * ∫ t, (η (boundaryPoint t))^2))
  let Q := max 0 (max (H/κ^2) (H/(κ*β/2))) + 1
  have hQ : 0 < Q := by
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_left (0 : ℝ) _))
  refine ⟨Q, hQ, ?_⟩
  intro a ha
  have hload := (BoundaryLineLipschitzDifference.integral_sq hr (fun t ↦ η (boundaryPoint t))
    (memLp_boundary hη.continuous.continuousOn hc 2) a).2
  have hs := mul_le_mul_of_nonneg_left hload (show 0 ≤ 2*κ*β⁻¹ by positivity)
  have he := hb a ha
  unfold RobinBulkBoundaryEstimate.Bound at he
  have htotal : κ^2 * (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) +
      κ*β/2 * (∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference u a t)^2) ≤ H := by
    dsimp only [H]
    nlinarith only [he, hs]
  have hbulk0 : 0 ≤ ∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2 :=
    integral_nonneg (fun x ↦ by positivity)
  have hboundary0 : 0 ≤ ∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference u a t)^2 :=
    integral_nonneg (fun t ↦ sq_nonneg _)
  have hbulk : (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤ H/κ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hκ)).mpr
    nlinarith [mul_nonneg (show 0 ≤ κ*β/2 by positivity) hboundary0]
  have hboundary : (∫ t, (η (boundaryPoint t) * BoundaryLineDifference.difference u a t)^2) ≤ H/(κ*β/2) := by
    apply (le_div_iff₀ (show 0 < κ*β/2 by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg κ) hbulk0]
  constructor
  · exact hbulk.trans ((le_max_left (H/κ^2) (H/(κ*β/2))).trans
      ((le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one)))
  · exact hboundary.trans ((le_max_right (H/κ^2) (H/(κ*β/2))).trans
      ((le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one)))

end SteklovLean.RobinUniformDifferenceEnergy

/-- info: 'SteklovLean.RobinUniformDifferenceEnergy.UniformBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinUniformDifferenceEnergy.UniformBound

/-- info: 'SteklovLean.RobinUniformDifferenceEnergy.of_lipschitz_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinUniformDifferenceEnergy.of_lipschitz_load
