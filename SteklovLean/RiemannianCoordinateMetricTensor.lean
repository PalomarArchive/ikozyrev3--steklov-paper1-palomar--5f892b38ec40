module

public import SteklovLean.RiemannianChristoffelIdentification
public import SteklovLean.ConformalFermiGeodesicSpeed
public import SteklovLean.ConformalFermiMixedVariation

@[expose] public section

/-! The actual chart Gram matrix assembled as a continuous bilinear tensor,
and its genuine Frechet derivative at interior chart points. -/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianCoordinateMetricTensor
open ClosableManifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

def basisTensor (i j : Fin 2) : E →L[ℝ] E →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap

def tensor (centre : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, chartGram I b centre ((extChartAt I centre).symm z) i j • basisTensor b i j

def tensorDerivative (centre : M) (z : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, (fderivWithin ℝ
    (fun y ↦ chartGram I b centre ((extChartAt I centre).symm y) i j)
    (extChartAt I centre).target z).smulRight (basisTensor b i j)

/-- The tensor derivative is proved from the regularity of the original
metric entries; it is not a prescribed derivative field. -/
theorem hasFDerivAt_tensor (centre : M) {z : E} (hz : z ∈ chartU I centre) :
    HasFDerivAt (tensor I b centre) (tensorDerivative I b centre z) z := by
  have hn : (extChartAt I centre).target ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_chartU I centre).mem_nhds hz)
      (chartU_subset_target I centre)
  unfold tensor tensorDerivative
  apply HasFDerivAt.fun_sum
  intro i _
  apply HasFDerivAt.fun_sum
  intro j _
  apply HasFDerivAt.smul_const
  exact ((RiemannianMetricChristoffel.regular_gram I b centre i j z
    (chartU_subset_target I centre hz)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.hasFDerivAt hn

@[simp] theorem basisTensor_apply (i j : Fin 2) (v w : E) :
    basisTensor b i j v w = b.coord i v * b.coord j w := by
  simp [basisTensor]

/-- Evaluation in the chosen basis recovers the original Gram entry. -/
theorem tensor_apply_basis (centre : M) (z : E) (i j : Fin 2) :
    tensor I b centre z (b i) (b j) =
      chartGram I b centre ((extChartAt I centre).symm z) i j := by
  classical
  fin_cases i <;> fin_cases j <;> simp [tensor, ContinuousLinearMap.sum_apply, Finsupp.single_apply]

/-- On arbitrary vectors this is the original pulled-back metric, not
merely a tensor with matching named diagonal entries. -/
theorem tensor_apply_eq_chartMetric (centre : M) (z v w : E) :
    tensor I b centre z v w =
      chartMetric I centre ((extChartAt I centre).symm z) v w := by
  have hb (i : Fin 2) : ∀ w : E,
      tensor I b centre z (b i) w =
        chartMetric I centre ((extChartAt I centre).symm z) (b i) w := by
    intro w
    rw [← b.sum_repr w]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simpa only [chartGram, LinearMap.BilinForm.toMatrix_apply] using
      tensor_apply_basis I b centre z i j
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb]

/-- Basis evaluation recovers exactly the already source-derived metric
partial derivative used in the Koszul compatibility formula. -/
theorem tensorDerivative_apply_basis (centre p : M) (i j k : Fin 2) :
    tensorDerivative I b centre (extChartAt I centre p) (b i) (b j) (b k) =
      RiemannianMetricChristoffel.metricDerivative I b centre p i j k := by
  classical
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorDerivative, ContinuousLinearMap.sum_apply, basisTensor,
    Finsupp.single_apply, RiemannianMetricChristoffel.metricDerivative]

/-- The new continuous tensor and its actual derivative satisfy the
source-derived compatibility identity on every basis triple. -/
theorem tensor_metric_compatible_basis (centre p : M)
    (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre) (i j k : Fin 2) :
    tensorDerivative I b centre (extChartAt I centre p) (b i) (b j) (b k) =
      tensor I b centre (extChartAt I centre p)
        (RiemannianChartHessian.coefficients I centre p (b i) (b j)) (b k) +
      tensor I b centre (extChartAt I centre p) (b j)
        (RiemannianChartHessian.coefficients I centre p (b i) (b k)) := by
  rw [tensorDerivative_apply_basis, tensor_apply_eq_chartMetric, tensor_apply_eq_chartMetric]
  have hp' : p ∈ (extChartAt I centre).source := by
    simpa only [extChartAt_source] using hp
  rw [(extChartAt I centre).left_inv hp']
  exact RiemannianChristoffelIdentification.metricDerivative_eq_inner_coefficients
    I b centre p hp hy i j k

/-- The trilinear expression for metric compatibility, bundled to allow
extension from basis triples by linearity in all three arguments. -/
def connectionDerivative (G : E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) G).comp Γ) +
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) G.flip).comp Γ)

@[simp] theorem connectionDerivative_apply (G : E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (a v w : E) :
    connectionDerivative G Γ a v w = G (Γ a v) w + G v (Γ a w) := rfl

/-- Full coordinate metric compatibility with the actual intrinsic
Levi-Civita connection, now on arbitrary triples of model vectors. -/
theorem tensor_metric_compatible (centre p : M)
    (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre) (a v w : E) :
    tensorDerivative I b centre (extChartAt I centre p) a v w =
      tensor I b centre (extChartAt I centre p)
        (RiemannianChartHessian.coefficients I centre p a v) w +
      tensor I b centre (extChartAt I centre p) v
        (RiemannianChartHessian.coefficients I centre p a w) := by
  let Γ := InducedLeviChristoffelTransition.chartChristoffel
    (RiemannianLeviCivita.connection (M := M) I) centre p
  have he : tensorDerivative I b centre (extChartAt I centre p) =
      connectionDerivative (tensor I b centre (extChartAt I centre p)) Γ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro k
    exact tensor_metric_compatible_basis I b centre p hp hy i j k
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => L a v w) he

/-- The constructed source connection read in the same coordinate chart. -/
def connection (centre : M) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  InducedLeviChristoffelTransition.chartChristoffel
    (RiemannianLeviCivita.connection (M := M) I) centre ((extChartAt I centre).symm z)

theorem coordinate_metric_compatible (centre : M) {z : E}
    (hz : z ∈ chartU I centre) (a v w : E) :
    tensorDerivative I b centre z a v w =
      tensor I b centre z (connection I centre z a v) w +
      tensor I b centre z v (connection I centre z a w) := by
  have hzT := chartU_subset_target I centre hz
  have hp : (extChartAt I centre).symm z ∈ (chartAt H centre).source := by
    simpa only [extChartAt_source] using (extChartAt I centre).map_target hzT
  have he := (extChartAt I centre).right_inv hzT
  have h := tensor_metric_compatible I b centre ((extChartAt I centre).symm z)
    hp (by simpa only [he] using hz) a v w
  simpa only [he, connection, RiemannianChartHessian.coefficients] using h

/-- Speed conservation for a supplied geodesic of the ORIGINAL intrinsic
connection in a chart. Neither a tensor derivative nor compatibility is
assumed: both are derived above from the source metric. -/
theorem source_speed_eq_initial (centre : M) {γ V : ℝ → E}
    {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S)
    (hchart : ∀ t ∈ S, γ t ∈ chartU I centre)
    (hγ : ∀ t ∈ S, HasDerivAt γ (V t) t)
    (hV : ∀ t ∈ S,
      HasDerivAt V (-(connection I centre (γ t) (V t) (V t))) t)
    {t t₀ : ℝ} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    ConformalFermiGeodesicSpeed.speedSq (tensor I b centre) γ V t =
      ConformalFermiGeodesicSpeed.speedSq (tensor I b centre) γ V t₀ := by
  exact ConformalFermiGeodesicSpeed.speedSq_eq_initial hS hc
    (fun u => tensorDerivative I b centre (γ u))
    (fun u => connection I centre (γ u))
    (fun u hu => hasFDerivAt_tensor I b centre (hchart u hu)) hγ hV
    (fun u hu => coordinate_metric_compatible I b centre (hchart u hu)) ht ht₀

theorem tensor_symm (centre : M) (z v w : E) :
    tensor I b centre z v w = tensor I b centre z w v := by
  rw [tensor_apply_eq_chartMetric, tensor_apply_eq_chartMetric]
  exact @real_inner_comm (TangentSpace I ((extChartAt I centre).symm z)) _ _
    (chartFrameFib I centre ((extChartAt I centre).symm z) w)
    (chartFrameFib I centre ((extChartAt I centre).symm z) v)

theorem connection_symm (centre : M) {z : E} (hz : z ∈ chartU I centre)
    (v w : E) : connection I centre z v w = connection I centre z w v := by
  have hp : (extChartAt I centre).symm z ∈ (chartAt H centre).source := by
    simpa only [extChartAt_source] using
      (extChartAt I centre).map_target (chartU_subset_target I centre hz)
  exact RiemannianChartHessian.coefficients_symm I centre _ hp v w

/-- Gauss orthogonality for a supplied variation of geodesics of the
original source metric. Compatibility, symmetry and torsion freedom are
all derived from the source construction, not assumed of an arbitrary tensor. -/
theorem source_gauss_orthogonality (centre : M) {γ V W B : ℝ → ℝ → E}
    {S J : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (hJ : IsOpen J)
    (hchart : ∀ t ∈ S, ∀ θ ∈ J, γ t θ ∈ chartU I centre)
    (hγt : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (fun u => γ u θ) (V t θ) t)
    (hVt : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (fun u => V u θ)
      (-(connection I centre (γ t θ) (V t θ) (V t θ))) t)
    (hWt : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (fun u => W u θ) (B t θ) t)
    (hγθ : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (γ t) (W t θ) θ)
    (hVθ : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (V t) (B t θ) θ)
    {t₀ t θ : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) (hθ : θ ∈ J)
    (hunit : ∀ η ∈ J, tensor I b centre (γ t₀ η) (V t₀ η) (V t₀ η) = 1)
    (horth : tensor I b centre (γ t₀ θ) (V t₀ θ) (W t₀ θ) = 0) :
    tensor I b centre (γ t θ) (V t θ) (W t θ) = 0 := by
  exact ConformalFermiGeodesicSpeed.gauss_orthogonality hS hc hJ
    (fun u η => tensorDerivative I b centre (γ u η))
    (fun u η => connection I centre (γ u η))
    (fun u hu η hη => hasFDerivAt_tensor I b centre (hchart u hu η hη))
    hγt hVt hWt hγθ hVθ
    (fun u hu η hη => coordinate_metric_compatible I b centre (hchart u hu η hη))
    (fun u _ η _ => tensor_symm I b centre (γ u η))
    (fun u hu η hη => connection_symm I centre (hchart u hu η hη))
    ht₀ ht hθ hunit horth

open ConformalFermiMixedVariation in
/-- Orthogonality for an actual C2 geodesic variation of the original
metric. The velocity, angular field and commuting mixed partials are
computed from f itself; only the geodesic equation and initial data remain. -/
theorem source_gauss_of_contDiffAt (centre : M) {f : ℝ × ℝ → E}
    {S J : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (hJ : IsOpen J)
    (hf : ∀ t ∈ S, ∀ θ ∈ J, ContDiffAt ℝ 2 f (t, θ))
    (hchart : ∀ t ∈ S, ∀ θ ∈ J, f (t, θ) ∈ chartU I centre)
    (hgeo : ∀ t ∈ S, ∀ θ ∈ J,
      HasDerivAt (fun u => normalField f u θ)
        (-(connection I centre (f (t, θ)) (normalField f t θ) (normalField f t θ))) t)
    {t₀ t θ : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) (hθ : θ ∈ J)
    (hunit : ∀ η ∈ J, tensor I b centre (f (t₀, η))
      (normalField f t₀ η) (normalField f t₀ η) = 1)
    (horth : tensor I b centre (f (t₀, θ))
      (normalField f t₀ θ) (angularField f t₀ θ) = 0) :
    tensor I b centre (f (t, θ)) (normalField f t θ) (angularField f t θ) = 0 := by
  exact source_gauss_orthogonality I b centre
    (γ := fun u η => f (u, η)) (V := normalField f)
    (W := angularField f) (B := mixedField f) hS hc hJ hchart
    (fun u hu η hη => normal_hasDerivAt (hf u hu η hη)) hgeo
    (fun u hu η hη => angular_normal_hasDerivAt (hf u hu η hη))
    (fun u hu η hη => angular_hasDerivAt (hf u hu η hη))
    (fun u hu η hη => normal_angular_hasDerivAt (hf u hu η hη))
    ht₀ ht hθ hunit horth

end SteklovLean.RiemannianCoordinateMetricTensor

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.hasFDerivAt_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.hasFDerivAt_tensor

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.tensorDerivative_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.tensorDerivative_apply_basis

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.tensor_metric_compatible_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.tensor_metric_compatible_basis

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.tensor_metric_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.tensor_metric_compatible

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.coordinate_metric_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.coordinate_metric_compatible

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.source_speed_eq_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.source_speed_eq_initial

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.source_gauss_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.source_gauss_orthogonality

/-- info: 'SteklovLean.RiemannianCoordinateMetricTensor.source_gauss_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateMetricTensor.source_gauss_of_contDiffAt
