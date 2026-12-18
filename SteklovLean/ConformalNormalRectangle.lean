module

public import SteklovLean.ConformalSmoothNormalChart
public import SteklovLean.ConformalNormalVariationUnitSpeed

@[expose] public section

/-! A common compact parameter rectangle inside the actual normal chart,
with seam parameters staying in the original physical boundary chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalRectangle
open ProductHalfPlaneC1Splice FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e



variable (z : E) (c : M)


/-- The radius is chosen from open chart geometry, not supplied as a
rectangle containment hypothesis. It also stays below the continuation scale. -/
theorem exists_normal_rectangle
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (φ : OpenPartialHomeomorph Plane Plane) (hφ : ((0, 0) : Plane) ∈ φ.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      Icc (-r) r ×ˢ Icc (-r) r ⊆ φ.source ∧
      Icc (-r) r ⊆ parameterDomain e z c := by
  let V : Set Plane := φ.source ∩ (univ ×ˢ parameterDomain e z c)
  have hV : IsOpen V := φ.open_source.inter
    (isOpen_univ.prod (isOpen_parameterDomain e z c hboundary))
  have h0V : ((0, 0) : Plane) ∈ V :=
    ⟨hφ, mem_univ _, zero_mem_parameterDomain e z c hz⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  let r := min (ρ / 2) (ε / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hrect : Icc (-r) r ×ˢ Icc (-r) r ⊆ V := by
    intro p hp
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, max_lt_iff]
    constructor <;> rw [abs_lt] <;> constructor <;>
      linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  refine ⟨r, hr, hrε, fun p hp => (hrect hp).1, ?_⟩
  intro θ hθ
  exact (hrect (show ((0, θ) : Plane) ∈ Icc (-r) r ×ˢ Icc (-r) r from
    ⟨⟨by linarith, hr.le⟩, hθ⟩)).2.2

end SteklovLean.ConformalNormalRectangle

/-- info: 'SteklovLean.ConformalNormalRectangle.exists_normal_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalRectangle.exists_normal_rectangle
