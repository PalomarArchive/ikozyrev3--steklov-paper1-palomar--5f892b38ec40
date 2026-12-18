module

public import SteklovLean.AffineMetricConnectionTransport
public import SteklovLean.RiemannianBoundaryMetricCompatibility
public import SteklovLean.ConformalContinuationAgreement
public import SteklovLean.ConformalExtendedNormalMetric

@[expose] public section

/-! The actual continued connection agrees with the original intrinsic
connection under reflected coordinates, including old-side boundary points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Topology
namespace SteklovLean.ConformalReflectedConnection
open ProductHalfPlaneC1Splice ConformalSourceMetricExtension
open ConformalExtendedMetricTensor ConformalRegionMetricReading ConformalExtendedGeodesic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)


local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance

theorem reflectedLinear_surjective : Function.Surjective (reflectedLinear b) := by
  intro v
  refine ⟨(-(b.repr v) 0, (b.repr v) 1), ?_⟩
  rw [reflectedLinear_apply]
  simpa only [reflectedVector, neg_neg, Fin.sum_univ_two] using b.sum_repr v

variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)

/-- Metric continuation on the old side determines the actual original
connection after reflection. The target connection equality is derived. -/
theorem connection_eq_source (z : E) (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {S : Set Plane} {x : Plane} (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x)
    (hSU : S ⊆ U) (hmap : MapsTo (reflectedPoint b z) S (extChartAt I c).target)
    (hA : EqOn A (entry I b c z 0 0) S)
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) S)
    (hC : EqOn C (entry I b c z 1 1) S) (u v : Plane) :
    reflectedLinear b (regionConnection U hU hne g centre x u v) =
      RiemannianCoordinateMetricTensor.connection I c (reflectedPoint b z x)
        (reflectedLinear b u) (reflectedLinear b v) := by
  obtain ⟨hd, _, hp, hs, hc⟩ :=
    ConformalRegionConnectionUniqueness.region_connection_data U hU hne g centre (hSU hx)
  have hm : ∀ y ∈ S, ∀ v w, regionTensor U hU hne g centre y v w =
      RiemannianCoordinateMetricTensor.tensor I b c (reflectedPoint b z y)
        (reflectedLinear b v) (reflectedLinear b w) := by
    intro y hy v w
    rw [ConformalContinuationAgreement.regionTensor_eq_coefficients U hU hne g centre
      A B C hmetric (hSU hy)]
    rw [RiemannianCoordinateMetricTensor.tensor_apply_eq_chartMetric,
      reflectedLinear_apply, reflectedLinear_apply]
    exact ConformalExtendedNormalMetric.tensor_eq_source I b c z y A B C
      (hA hy) (hB hy) (hC hy) v w
  have hsur := reflectedLinear_surjective b
  have hpos : ∀ w : E, w ≠ 0 → 0 <
      RiemannianCoordinateMetricTensor.tensor I b c (reflectedPoint b z x) w w := by
    intro w hw
    obtain ⟨v, rfl⟩ := hsur w
    rw [← hm x hx]
    apply hp
    intro hv
    exact hw (by rw [hv, map_zero])
  apply AffineMetricConnectionTransport.connection_transport (reflectedLinear b) hsur
    (RiemannianCoordinateMetricTensor.tensor I b c (reflectedPoint b z x))
    (regionTensor U hU hne g centre x)
    (fderivWithin ℝ (RiemannianCoordinateMetricTensor.tensor I b c)
      (extChartAt I c).target (reflectedPoint b z x))
    (fderiv ℝ (regionTensor U hU hne g centre) x)
    _ _ (RiemannianCoordinateMetricTensor.tensor_symm I b c _) hpos _ hs
    (RiemannianBoundaryMetricCompatibility.metric_compatible_on_target I b c (hmap hx))
    hc (hm x hx) _ u v
  · intro a d
    exact RiemannianChartHessian.coefficients_symm I c _
      (by simpa only [extChartAt_source] using (extChartAt I c).map_target (hmap hx)) a d
  · exact AffineMetricConnectionTransport.metric_derivative_pullback hx hu
      (RiemannianBoundaryMetricCompatibility.tensor_hasFDerivWithinAt I b c (hmap hx))
      hd.hasFDerivAt.hasFDerivWithinAt
      (reflectedPoint_hasFDerivAt b z x).hasFDerivWithinAt hmap hm

/-- The retained old half-rectangle supplies unique differential even at t=0. -/
theorem connection_eq_source_on_old_rectangle (z : E) (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {r : ℝ} (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hmap : MapsTo (reflectedPoint b z) (Ioc (-r) 0 ×ˢ Ioo (-r) r)
      (extChartAt I c).target)
    (hA : EqOn A (entry I b c z 0 0) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC : EqOn C (entry I b c z 1 1) (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    {x : Plane} (hx : x ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r) (u v : Plane) :
    reflectedLinear b (regionConnection U hU hne g centre x u v) =
      RiemannianCoordinateMetricTensor.connection I c (reflectedPoint b z x)
        (reflectedLinear b u) (reflectedLinear b v) :=
  connection_eq_source I b c U hU hne g centre z A B C hmetric hx
    (((uniqueDiffOn_Ioc (-r) 0).prod (uniqueDiffOn_Ioo (-r) r)) x hx)
    hSU hmap hA hB hC u v

end SteklovLean.ConformalReflectedConnection

/-- info: 'SteklovLean.ConformalReflectedConnection.reflectedLinear_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedConnection.reflectedLinear_surjective

/-- info: 'SteklovLean.ConformalReflectedConnection.connection_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedConnection.connection_eq_source

/-- info: 'SteklovLean.ConformalReflectedConnection.connection_eq_source_on_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedConnection.connection_eq_source_on_old_rectangle
