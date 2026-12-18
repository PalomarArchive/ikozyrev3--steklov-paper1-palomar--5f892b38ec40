module

public import SteklovLean.RiemannianBoundaryChristoffelTransition
public import SteklovLean.RiemannianCoordinateMetricTensor
public import SteklovLean.RiemannianSmoothChristoffel

@[expose] public section

/-! Metric compatibility of the actual original connection at boundary chart
points, expressed using the canonical within-derivative of the source tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Manifold Module
open scoped Topology ContDiff BigOperators
namespace SteklovLean.RiemannianBoundaryMetricCompatibility
open RiemannianCoordinateMetricTensor ClosableManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)
include b
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance


theorem tensor_smooth_on_target (c : M) :
    ContDiffOn ℝ ∞ (tensor I b c) (extChartAt I c).target := by
  unfold tensor
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (RiemannianSmoothChristoffel.smooth_gram I b c i j).smul_const _

theorem tensor_hasFDerivWithinAt (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) :
    HasFDerivWithinAt (tensor I b c)
      (fderivWithin ℝ (tensor I b c) (extChartAt I c).target y) (extChartAt I c).target y :=
  ((tensor_smooth_on_target I b c).differentiableOn (by simp) y hy).hasFDerivWithinAt

/-- Full original-metric compatibility, including the actual boundary seam. -/
theorem metric_compatible_on_target (c : M) {y : E} (hy : y ∈ (extChartAt I c).target)
    (u v w : E) :
    fderivWithin ℝ (tensor I b c) (extChartAt I c).target y u v w =
      tensor I b c y (connection I c y u v) w + tensor I b c y v (connection I c y u w) := by
  have hG := (tensor_smooth_on_target I b c).continuousOn
  have hD := ((tensor_smooth_on_target I b c).fderivWithin
    (uniqueDiffOn_extChartAt_target c) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn
  have hC : ContinuousOn (connection I c) (extChartAt I c).target := by
    apply (RiemannianBoundaryChristoffelTransition.continuousOn_coefficients I b c).comp
      (continuousOn_extChartAt_symm c)
    intro z hz
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  have hl := ((hD.clm_apply (continuousOn_const (c := u))).clm_apply
    (continuousOn_const (c := v))).clm_apply (continuousOn_const (c := w))
  have hr := ((hG.clm_apply ((hC.clm_apply (continuousOn_const (c := u))).clm_apply
    (continuousOn_const (c := v)))).clm_apply (continuousOn_const (c := w))).add
    ((hG.clm_apply (continuousOn_const (c := v))).clm_apply
      ((hC.clm_apply (continuousOn_const (c := u))).clm_apply (continuousOn_const (c := w))))
  have he : EqOn
      (fun z => fderivWithin ℝ (tensor I b c) (extChartAt I c).target z u v w)
      (fun z => tensor I b c z (connection I c z u v) w + tensor I b c z v (connection I c z u w))
      (interior (extChartAt I c).target) := by
    intro z hz
    have hzU : z ∈ chartU I c :=
      ⟨interior_subset hz, interior_mono (extChartAt_target_subset_range c) hz⟩
    dsimp only
    rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset),
      (hasFDerivAt_tensor I b c hzU).fderiv]
    exact coordinate_metric_compatible I b c hzU u v w
  exact he.of_subset_closure hl hr interior_subset extChartAt_target_subset_closure_interior hy

end SteklovLean.RiemannianBoundaryMetricCompatibility

/-- info: 'SteklovLean.RiemannianBoundaryMetricCompatibility.tensor_smooth_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryMetricCompatibility.tensor_smooth_on_target

/-- info: 'SteklovLean.RiemannianBoundaryMetricCompatibility.tensor_hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryMetricCompatibility.tensor_hasFDerivWithinAt

/-- info: 'SteklovLean.RiemannianBoundaryMetricCompatibility.metric_compatible_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryMetricCompatibility.metric_compatible_on_target
