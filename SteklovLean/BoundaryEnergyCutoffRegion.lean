module

public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceTangentCoefficientBound
public import SteklovLean.BoundaryDifferenceModelNeighborhood

@[expose] public section

noncomputable section
open Set Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
namespace SteklovLean.BoundaryEnergyCutoffRegion
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Choose the convex coefficient region and the normalized energy cutoff together.
Both original model endpoints stay in that same region for every small tangent step. -/
theorem exists_region (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I)) :
    ∃ (r D : ℝ) (K : Set E) (U : Set CoordinatePlane) (η : CoordinatePlane → ℝ),
      0 < r ∧ 0 < D ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ (extChartAt I c).target ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) ∧
      ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ,
        ‖a • halfSpaceBasis e 1‖ ≤ r/2 →
        (T).symm x ∈ K ∧ (T).symm (tangentShift a x) ∈ K := by
  obtain ⟨r, hr, hK, hconv, hKT, hshift⟩ :=
    BoundaryConvexCoefficientRegion.exists_region c hz
  let U : Set CoordinatePlane := (T).symm ⁻¹' Metric.ball z (r/2)
  have hU : IsOpen U := Metric.isOpen_ball.preimage (T).symm.continuous
  have hzU : T z ∈ U := by
    change (T).symm (T z) ∈ Metric.ball z (r/2)
    simpa using (show (0 : ℝ) < r/2 by linarith)
  obtain ⟨η, D, hη, hc, hs, hone, hnorm, hD, hd⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := T z)) hU
      (singleton_subset_iff.mpr hzU)
  refine ⟨r, D, Metric.closedBall z r ∩ range I, U, η,
    hr, hD, hK, hconv, hKT, hU, hη, hc, hs, hone _ (mem_singleton _), hnorm, hd, ?_, ?_⟩
  · intro y hy hUy
    have hb : y ∈ Metric.ball z (r/2) := by
      simpa only [U, mem_preimage, Homeomorph.symm_apply_apply] using hUy
    exact hKT ⟨Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hb), hy⟩
  · intro x hx a ha
    have hb : (T).symm x ∈ Metric.closedBall z (r/2) :=
      Metric.ball_subset_closedBall (hs hx.1)
    have hm := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hzb hx.2
    refine ⟨⟨Metric.closedBall_subset_closedBall (by linarith) hb, hm⟩, ?_⟩
    rw [HalfSpaceTangentCoefficientBound.uncenter_shift]
    exact hshift _ ⟨hb, hm⟩ _ ha (HalfSpaceTangentCoefficientBound.range_shift e hm a)

end SteklovLean.BoundaryEnergyCutoffRegion

/-- info: 'SteklovLean.BoundaryEnergyCutoffRegion.exists_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyCutoffRegion.exists_region
