module

public import SteklovLean.RiemannianCoordinateMetricTensor
public import SteklovLean.RiemannianSmoothConormal

@[expose] public section

/-! Initial normal data obtained from the ORIGINAL smooth metric.
The first basis direction is the chosen inward chart direction, the second
is tangent. This file does not construct a normal geodesic flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ConformalFermiInitialNormal
open RiemannianChartConormal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- Coordinate representative of the previously constructed unit conormal. -/
def normal (p : M) : E :=
  conormalCoeff I b c 0 p • b 0 + conormalCoeff I b c 1 p • b 1

theorem frame_normal (p : M) (hp : p ∈ (chartAt H c).source) :
    chartFrameFib I c p (normal I b c p) = conormal I b c p := by
  rw [normal, conormal_eq_coefficients]
  simp only [chartFrameFib, map_add, map_smul, chartFrame_eq_symmL I hp]
  rfl

/-- Smoothness is inherited from the already proved source conormal
coefficients, including points on the physical chart boundary. -/
theorem contMDiffAt_normal (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (normal I b c) p := by
  exact ((RiemannianSmoothConormal.contMDiffAt_conormalCoeff I b c p hp 0).smul
    contMDiffAt_const).add
    ((RiemannianSmoothConormal.contMDiffAt_conormalCoeff I b c p hp 1).smul
      contMDiffAt_const)

theorem normal_outward (p : M) (hp : p ∈ (chartAt H c).source) :
    b.repr (normal I b c p) 0 < 0 := by
  simpa [normal, conormalCoeff] using neg_neg_of_pos (normalScale_pos I b c p hp)

/-- The initial normal has unit length for the exact source coordinate
tensor. No interior-chart assumption is used here. -/
theorem tensor_normal_unit (p : M) (hp : p ∈ (chartAt H c).source) :
    RiemannianCoordinateMetricTensor.tensor I b c (extChartAt I c p)
      (normal I b c p) (normal I b c p) = 1 := by
  rw [RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric]
  have hp' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  rw [(extChartAt I c).left_inv hp']
  change inner ℝ (chartFrameFib I c p (normal I b c p))
    (chartFrameFib I c p (normal I b c p)) = 1
  rw [frame_normal I b c p hp]
  exact conormal_unit I b c p hp

/-- Orthogonality to every vector in the coordinate boundary tangent line. -/
theorem tensor_normal_orthogonal (p : M) (hp : p ∈ (chartAt H c).source)
    (v : E) (hv : b.repr v 0 = 0) :
    RiemannianCoordinateMetricTensor.tensor I b c (extChartAt I c p)
      (normal I b c p) v = 0 := by
  rw [RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric]
  have hp' : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  rw [(extChartAt I c).left_inv hp']
  change inner ℝ (chartFrameFib I c p (normal I b c p)) (chartFrameFib I c p v) = 0
  rw [frame_normal I b c p hp]
  exact conormal_orthogonal_tangent I b c p hp v hv
/-- The actual normal and any nonzero boundary tangent form independent
initial directions. This is the transversality needed for a collar chart. -/
theorem normal_tangent_linearIndependent (p : M) (hp : p ∈ (chartAt H c).source)
    (v : E) (hv : b.repr v 0 = 0) (hv0 : v ≠ 0) :
    LinearIndependent ℝ ![normal I b c p, v] := by
  rw [linearIndependent_fin2]
  refine ⟨hv0, ?_⟩
  intro a he
  have he0 := congrArg (fun w : E => b.repr w 0) he
  have hn := normal_outward I b c p hp
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hv, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at he0
  linarith

end SteklovLean.ConformalFermiInitialNormal

/-- info: 'SteklovLean.ConformalFermiInitialNormal.frame_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.frame_normal

/-- info: 'SteklovLean.ConformalFermiInitialNormal.contMDiffAt_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.contMDiffAt_normal

/-- info: 'SteklovLean.ConformalFermiInitialNormal.normal_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.normal_outward

/-- info: 'SteklovLean.ConformalFermiInitialNormal.tensor_normal_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.tensor_normal_unit

/-- info: 'SteklovLean.ConformalFermiInitialNormal.tensor_normal_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.tensor_normal_orthogonal

/-- info: 'SteklovLean.ConformalFermiInitialNormal.normal_tangent_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiInitialNormal.normal_tangent_linearIndependent
