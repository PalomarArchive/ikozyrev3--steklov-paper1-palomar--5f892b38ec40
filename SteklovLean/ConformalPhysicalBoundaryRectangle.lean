module

public import SteklovLean.ConformalSourceMetricExtension
public import SteklovLean.FullChartBoundaryParameter

@[expose] public section

/-! Actual finite old rectangles at physical boundary points. Their
existence follows from relative openness of the ORIGINAL chart target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Manifold
open scoped Topology ContDiff
namespace SteklovLean.ConformalPhysicalBoundaryRectangle
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension

/-- A one-sided neighborhood of the seam contains an old closed rectangle. -/
theorem exists_rectangle_of_mem_nhdsWithin {S : Set Plane}
    (hS : S ∈ 𝓝[left] ((0, 0) : Plane)) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (-2*ε) 0 ×ˢ Icc (-2*ε) (2*ε) ⊆ S := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS
  refine ⟨r/4, by positivity, ?_⟩
  intro p hp
  apply hsub
  refine ⟨?_, ⟨hp.1.2, trivial⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [sub_zero, max_lt_iff]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

theorem reflectedPoint_mem_range {z : E} (hz : z ∈ frontier (range I))
    {p : Plane} (hp : p ∈ left) : reflectedPoint b z p ∈ range I := by
  rw [ModelWithCorners.transContinuousLinearEquiv_range, e.image_eq_preimage_symm,
    mem_preimage, range_modelWithCornersEuclideanHalfSpace]
  have h0 := coordinate_zero_of_model_boundary e z hz
  change 0 ≤ (e.symm (reflectedPoint b z p)) 0
  simp only [reflectedPoint, map_add, map_sub, map_smul, halfSpaceBasis_image]
  have hp0 : p.1 ≤ 0 := hp.1
  simpa [h0, PiLp.single_apply] using neg_nonneg.mpr hp0

/-- No rectangle containment is assumed: a physical boundary point in
the actual chart target supplies its own positive rectangle size. -/
theorem exists_physical_rectangle (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ ε : ℝ, 0 < ε ∧ MapsTo (reflectedPoint b z)
      (Icc (-2*ε) 0 ×ˢ Icc (-2*ε) (2*ε)) (extChartAt I c).target := by
  have ht : Tendsto (reflectedPoint b z) (𝓝[left] ((0, 0) : Plane))
      (𝓝[range I] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (reflectedPoint_smooth b z).continuous.tendsto ((0, 0) : Plane)
      simpa [reflectedPoint] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact reflectedPoint_mem_range e hboundary hp
  exact exists_rectangle_of_mem_nhdsWithin
    (ht (extChartAt_target_mem_nhdsWithin_of_mem hz))
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The physical boundary point and ORIGINAL smooth metric determine a
positive local continuation, without supplied rectangle size or coefficient data. -/
theorem exists_physical_metric_extension (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane), 0 < ε ∧
      IsOpen U ∧ (0, 0) ∈ U ∧
      ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ C U ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      ∀ p ∈ U, ∀ v : Plane, v ≠ (0, 0) →
        0 < A p*v.1^2 + 2*B p*v.1*v.2 + C p*v.2^2 := by
  obtain ⟨ε, hε, hmap⟩ := exists_physical_rectangle e c hz hboundary
  obtain ⟨A, B, C, U, h⟩ := exists_source_metric_extension I b c z hε hε hmap
  exact ⟨ε, A, B, C, U, hε, h⟩

end SteklovLean.ConformalPhysicalBoundaryRectangle

/-- info: 'SteklovLean.ConformalPhysicalBoundaryRectangle.exists_rectangle_of_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalBoundaryRectangle.exists_rectangle_of_mem_nhdsWithin

/-- info: 'SteklovLean.ConformalPhysicalBoundaryRectangle.reflectedPoint_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalBoundaryRectangle.reflectedPoint_mem_range

/-- info: 'SteklovLean.ConformalPhysicalBoundaryRectangle.exists_physical_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalBoundaryRectangle.exists_physical_rectangle

/-- info: 'SteklovLean.ConformalPhysicalBoundaryRectangle.exists_physical_metric_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalBoundaryRectangle.exists_physical_metric_extension
