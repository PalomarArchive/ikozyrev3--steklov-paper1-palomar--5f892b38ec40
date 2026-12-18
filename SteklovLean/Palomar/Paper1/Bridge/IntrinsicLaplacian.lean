module

public import SteklovLean.Palomar.Paper1.Bridge.ChartLaplacian
public import SteklovLean.RiemannianSmoothLaplacian

@[expose] public section

/-! B1.2: the literal Challenge Laplace--Beltrami operator is the library's
intrinsic Levi--Civita Laplacian for the actual induced metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

def surfaceMetricOne : ContMDiffRiemannianMetric I 1 Plane (fun p : M ↦ TangentSpace I p) :=
  HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric (surfaceC2Immersion S)

theorem laplacianAt_eq_intrinsic (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (p : M) (hp : p ∉ I.boundary M) :
    laplacianAt S.position u p =
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf I (surfaceMetricOne S) u p := by
  let g := surfaceMetricOne S
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 Plane (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have ha : extChartAt I p p ∈ ClosableManifold.chartU I p :=
    ⟨mem_extChartAt_target p, (I.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
  have hcoord := laplacianAt_eq_coordinate S u p hp
  have hintr := RiemannianCoordinateLaplacian.metricLaplacian_chartRep_eq_covariantLaplacian
    I standardBasis p hu ha
  change laplacianAt S.position u p =
    CovariantHessian.laplacian I (RiemannianLeviCivita.connection (M := M) I) u p
  simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hcoord.trans hintr

/-- Interior harmonicity extends to the physical boundary by continuity and density. -/
theorem harmonic_iff_intrinsic (u : M → ℝ) :
    Harmonic S.position u ↔ ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ p, RiemannianCoordinateLaplacian.intrinsicLaplacianOf I
        (surfaceMetricOne S) u p = 0 := by
  constructor
  · rintro ⟨hu, hz⟩
    refine ⟨hu, ?_⟩
    let g := surfaceMetricOne S
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Plane (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 Plane (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    have hu2 : ContMDiff I 𝓘(ℝ, ℝ) 2 u := hu.of_le (by simp)
    have hc : Continuous (RiemannianSmoothChartFlux.laplacianField I u) := by
      have he : RiemannianSmoothChartFlux.laplacianField I u =
          CovariantHessian.laplacian I (RiemannianLeviCivita.connection (M := M) I) u :=
        funext (RiemannianCoordinateLaplacian.laplacianField_eq_covariantLaplacian I hu2)
      rw [he]
      exact CovariantHessian.laplacian_continuous I _
        (RiemannianLeviCivita.connection_contMDiff_zero I)
        (ContGrad.contMDiff_grad_of_contMDiff_two I hu2)
    have heq : RiemannianSmoothChartFlux.laplacianField I u = fun _ ↦ (0 : ℝ) := by
      apply Continuous.ext_on (BoundaryConstantNeighborhood.dense_interior (M := M) I
        standardBasis.addHaar standardBasis)
        hc continuous_const
      intro p hp
      have hp' : p ∉ I.boundary M :=
        (I.isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
      rw [RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf I g hu2 p,
        ← laplacianAt_eq_intrinsic S u hu2 p hp']
      exact hz p hp'
    intro p
    rw [← RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf I g hu2 p]
    exact congrFun heq p
  · rintro ⟨hu, hz⟩
    refine ⟨hu, fun p hp ↦ ?_⟩
    rw [laplacianAt_eq_intrinsic S u (hu.of_le (by simp)) p hp]
    exact hz p

end Palomar.Paper1.Bridge
