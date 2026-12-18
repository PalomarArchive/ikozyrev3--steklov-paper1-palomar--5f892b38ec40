module

public import SteklovLean.BoundaryFluxDifferenceBound

@[expose] public section

noncomputable section
open Set Filter Manifold Module
open scoped Topology Manifold ContDiff
namespace SteklovLean.BoundaryConvexCoefficientRegion
open ImmersionCoordinates ImmersionFluxDerivatives
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] (c : M)

/-- A convex compact full-target region with a smaller ball and displacement reserve. -/
theorem exists_region {z : E} (hz : z ∈ (extChartAt I c).target) :
    ∃ r : ℝ, 0 < r ∧
      IsCompact (Metric.closedBall z r ∩ range I) ∧
      Convex ℝ (Metric.closedBall z r ∩ range I) ∧
      Metric.closedBall z r ∩ range I ⊆ (extChartAt I c).target ∧
      ∀ x ∈ Metric.closedBall z (r/2) ∩ range I, ∀ v : E,
        ‖v‖ ≤ r/2 → x + v ∈ range I → x + v ∈ Metric.closedBall z r ∩ range I := by
  obtain ⟨r, hr, hsub⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall (range I)).mem_iff.mp
    (extChartAt_target_mem_nhdsWithin_of_mem hz)
  refine ⟨r, hr, (isCompact_closedBall z r).inter_right I.isClosed_range,
    (convex_closedBall z r).inter I.convex_range, hsub, ?_⟩
  intro x hx v hv hvr
  refine ⟨?_, hvr⟩
  have hxnorm : ‖x-z‖ ≤ r/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.1
  rw [Metric.mem_closedBall, dist_eq_norm]
  have he : x + v - z = (x-z)+v := by abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith [hxnorm])

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]

/-- The original coefficient bound on a geometrically constructed boundary region.
The remaining range condition expresses that the displacement stays in the model. -/
theorem coefficient_bound (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E)
    {z : E} (hz : z ∈ (extChartAt I c).target) (i j : Fin 2) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      Metric.closedBall z r ∩ range I ⊆ (extChartAt I c).target ∧
      ∀ x ∈ Metric.closedBall z (r/2) ∩ range I, ∀ (v : E) (a : ℝ),
        a ≠ 0 → ‖a • v‖ ≤ r/2 → x + a • v ∈ range I →
        ‖(fluxCoeff F b c i j ((extChartAt I c).symm (x + a • v)) -
          fluxCoeff F b c i j ((extChartAt I c).symm x)) / a‖ ≤ C * ‖v‖ := by
  obtain ⟨r, hr, hK, hconv, hKT, hshift⟩ := exists_region c hz
  obtain ⟨C, hC, hb⟩ := BoundaryFluxDifferenceBound.difference_quotient F b c hK hconv hKT i j
  refine ⟨r, C, hr, hC, hKT, ?_⟩
  intro x hx v a ha hav har
  have hxK : x ∈ Metric.closedBall z r ∩ range I :=
    ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  exact hb x v a ha hxK (hshift x hx (a • v) hav har)

end SteklovLean.BoundaryConvexCoefficientRegion

/-- info: 'SteklovLean.BoundaryConvexCoefficientRegion.exists_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConvexCoefficientRegion.exists_region

/-- info: 'SteklovLean.BoundaryConvexCoefficientRegion.coefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConvexCoefficientRegion.coefficient_bound
