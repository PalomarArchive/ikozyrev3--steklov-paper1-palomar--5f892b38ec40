module

public import SteklovLean.BoundaryHalfBallShrink
public import SteklovLean.LocalPhysicalL2Assembly

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryHalfBallNeighborhood
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every positive centered closed half-ball pulls back to a physical
neighborhood of its boundary center. No target inclusion is required. -/
theorem image_mem_nhds (c : M) (hc : c ∈ (I).boundary M) {r : ℝ} (hr : 0 < r) :
    let z := extChartAt I c c
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    (extChartAt I c).symm '' (T.symm ''
      (Metric.closedBall (T z) r ∩ upperHalfPlane)) ∈ 𝓝 c := by
  intro z T
  have hcont : ContinuousAt (fun x : M ↦ T (extChartAt I c x)) c :=
    T.continuous.continuousAt.comp (continuousAt_extChartAt c)
  have hsource : (extChartAt I c).source ∈ 𝓝 c := by
    simpa only [extChartAt_source] using
      (chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds (mem_chart_source _ _)
  filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds (T z) hr), hsource]
    with x hx hxS
  refine ⟨extChartAt I c x, ⟨T (extChartAt I c x), ⟨?_, ?_⟩,
    T.symm_apply_apply _⟩, (extChartAt I c).left_inv hxS⟩
  · exact Metric.ball_subset_closedBall hx
  · exact HalfSpaceEnergyLift.center_mem_upper e z hc
      (extChartAt_target_subset_range c ((extChartAt I c).map_source hxS))

/-- Interior L2 neighborhoods and the derived boundary half-balls imply L2 on
all physical compacts, including those crossing the boundary. -/
theorem on_compacts [MeasurableSpace M] [SecondCountableTopology M]
    (μ : Measure M) (N : M → ℝ) (hn : ∀ p, 0 ≤ N p)
    (hi : ∀ c ∈ (I).interior M, ∃ K : Set M, IsCompact K ∧ K ⊆ (I).interior M ∧
      (∃ V : Set M, IsOpen V ∧ c ∈ V ∧ V ⊆ K) ∧ MemLp N 2 (μ.restrict K))
    (hb : ∀ (c : M) (z : E), z ∈ frontier (range I) → z ∈ (extChartAt I c).target →
      ∃ r : ℝ, 0 < r ∧
        let T := affine (coordinateFrame e) (-coordinateFrame e z)
        MemLp N 2 (μ.restrict ((extChartAt I c).symm '' (T.symm ''
          (Metric.closedBall (T z) r ∩ upperHalfPlane))))) :
    LocallyIntegrable (fun p ↦ (N p)^2) μ ∧ AEStronglyMeasurable N μ ∧
      ∀ K : Set M, IsCompact K → MemLp N 2 (μ.restrict K) := by
  have hs : LocallyIntegrable (fun p ↦ (N p)^2) μ := by
    intro c
    rcases (I).isInteriorPoint_or_isBoundaryPoint c with hc | hc
    · obtain ⟨K, hK, hKI, ⟨V, hV, hcV, hVK⟩, hL⟩ := hi c hc
      exact ⟨K, Filter.mem_of_superset (hV.mem_nhds hcV) hVK, hL.integrable_sq⟩
    · obtain ⟨r, hr, hL⟩ := hb c (extChartAt I c c) hc (mem_extChartAt_target c)
      exact ⟨_, image_mem_nhds e c hc hr, hL.integrable_sq⟩
  have hm : AEStronglyMeasurable N μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable).congr
    exact Filter.Eventually.of_forall (fun p ↦ Real.sqrt_sq (hn p))
  exact ⟨hs, hm, fun K hK ↦
    (memLp_two_iff_integrable_sq hm.restrict).mpr (hs.integrableOn_isCompact hK)⟩

end SteklovLean.BoundaryHalfBallNeighborhood

/-- info: 'SteklovLean.BoundaryHalfBallNeighborhood.image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfBallNeighborhood.image_mem_nhds

/-- info: 'SteklovLean.BoundaryHalfBallNeighborhood.on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfBallNeighborhood.on_compacts
