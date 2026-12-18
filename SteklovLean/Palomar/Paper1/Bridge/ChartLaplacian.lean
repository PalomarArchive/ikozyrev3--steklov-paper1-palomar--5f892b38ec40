module

public import SteklovLean.Palomar.Paper1.Bridge.ChartMetric

@[expose] public section

/-! Exact local equality of the self-contained divergence formula and the
library coordinate Laplacian. All coefficients use the same induced metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

theorem laplacianAt_eq_coordinate (u : M → ℝ) (p : M) (hp : p ∉ I.boundary M) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨(surfaceMetric S).toRiemannianMetric⟩
    laplacianAt S.position u p =
      CoordinateConformalLaplacian.metricLaplacian standardBasis
        (RiemannianCoordinateLaplacian.chartMetric I standardBasis p)
        (ClosableManifold.chartRep I p u) (extChartAt I p p) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨(surfaceMetric S).toRiemannianMetric⟩
  let a := extChartAt I p p
  let C := Palomar.Paper1.chartMetric S.position p
  let G := RiemannianCoordinateLaplacian.chartMetric I standardBasis p
  let U := u ∘ (extChartAt I p).symm
  let V := ClosableManifold.chartRep I p u
  have ha : a ∈ ClosableManifold.chartU I p :=
    ⟨mem_extChartAt_target p, (I.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
  have hGC : C =ᶠ[𝓝 a] G := by
    filter_upwards [(ClosableManifold.isOpen_chartU I p).mem_nhds ha] with y hy
    exact challenge_chartMetric_eq S p hy
  have hUV : U =ᶠ[𝓝 a] V := by
    filter_upwards [(ClosableManifold.isOpen_chartU I p).mem_nhds ha] with y hy
    exact (ClosableManifold.chartRep_eq_of_mem I p u hy).symm
  have hdUV : fderiv ℝ U =ᶠ[𝓝 a] fderiv ℝ V := hUV.fderiv
  let flux := fun (T : Plane → Matrix (Fin 2) (Fin 2) ℝ) (R : Plane → ℝ)
      (i : Fin 2) (y : Plane) ↦
    Real.sqrt (T y).det * ∑ j, (T y)⁻¹ i j * fderiv ℝ R y (planeBasis j)
  have hflux (i : Fin 2) : flux C U i =ᶠ[𝓝 a] flux G V i := by
    filter_upwards [hGC, hdUV] with y hy hdy
    simp only [flux, hy, hdy]
  have hsum : (∑ i, fderiv ℝ (flux C U i) a (planeBasis i)) =
      ∑ i, fderiv ℝ (flux G V i) a (planeBasis i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hflux i).fderiv_eq]
  unfold laplacianAt CoordinateConformalLaplacian.metricLaplacian
    CoordinateConformalLaplacian.laplacian
  simp only [standardBasis_apply]
  change (∑ i, fderiv ℝ (flux C U i) a (planeBasis i)) / Real.sqrt (C a).det =
    (Real.sqrt (G a).det)⁻¹ * ∑ i, fderiv ℝ (flux G V i) a (planeBasis i)
  rw [hsum, hGC.self_of_nhds, div_eq_mul_inv, mul_comm]

end Palomar.Paper1.Bridge
