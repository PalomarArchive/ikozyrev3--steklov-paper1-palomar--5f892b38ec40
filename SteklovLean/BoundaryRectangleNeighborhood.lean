module

public import SteklovLean.PairChartAreaMeasure

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryRectangleNeighborhood
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A positive boundary rectangle in the actual target has a physical image
which is a neighbourhood in the manifold topology, including at the boundary. -/
theorem image_mem_nhds (c : M) (hc : c ∈ (I).boundary M) {s : ℝ} (hs : 0 < s)
    (hKT : (Icc 0 s).prod
      (Icc (((fromPair e).symm (extChartAt I c c)).2-s)
        (((fromPair e).symm (extChartAt I c c)).2+s)) ⊆ planeTarget e c) :
    point e c '' ((Icc 0 s).prod
      (Icc (((fromPair e).symm (extChartAt I c c)).2-s)
        (((fromPair e).symm (extChartAt I c c)).2+s))) ∈ 𝓝 c := by
  let P := fun x : M ↦ (fromPair e).symm (extChartAt I c x)
  let p := P c
  have hp : p.1 = 0 := by
    rw [normal_coordinate]
    exact coordinate_zero_of_model_boundary e (extChartAt I c c) hc
  have hcont : ContinuousAt P c := (fromPair e).symm.continuous.continuousAt.comp
    (continuousAt_extChartAt c)
  have hsource : (extChartAt I c).source ∈ 𝓝 c := by
    simpa only [extChartAt_source] using
      (chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds (mem_chart_source _ _)
  filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds p hs), hsource] with x hx hxS
  have hdist : dist (P x) p < s := hx
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hp, sub_zero] at hdist
  have hpos : 0 ≤ (P x).1 := by
    have hR := extChartAt_target_subset_range c ((extChartAt I c).map_source hxS)
    have hmem : P x ∈ (fromPair e) ⁻¹' range I := by
      simpa only [Set.mem_preimage, P, ContinuousLinearEquiv.apply_symm_apply] using hR
    rwa [HalfSpaceBoundaryPrimitive.preimage_range e] at hmem
  have hK : P x ∈ (Icc 0 s).prod (Icc (p.2-s) (p.2+s)) := by
    have htan := abs_lt.mp hdist.2
    exact ⟨⟨hpos, (le_abs_self _).trans hdist.1.le⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨P x, hK, ?_⟩
  rw [point_eq_fromPair e c (hKT hK)]
  simp only [P, ContinuousLinearEquiv.apply_symm_apply, (extChartAt I c).left_inv hxS]

end SteklovLean.BoundaryRectangleNeighborhood

/-- info: 'SteklovLean.BoundaryRectangleNeighborhood.image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRectangleNeighborhood.image_mem_nhds
