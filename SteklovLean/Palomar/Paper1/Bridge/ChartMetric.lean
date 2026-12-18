module

public import SteklovLean.Palomar.Paper1.Bridge.InducedMetric
public import SteklovLean.ImmersionThreeDimensionalBridge
public import SteklovLean.ImmersionSecondFundamentalFormSymmetry
public import SteklovLean.RiemannianCoordinateLaplacian

@[expose] public section

/-! B1.2: compare the literal coordinate Gram matrix with the original
physical pullback metric on every honest interior chart point. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
open ImmersionGaussTensoriality ImmersionPullbackMetric ImmersionSecondFundamentalFormSymmetry

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

abbrev standardBasis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

@[simp] theorem standardBasis_apply (i : Fin 2) : standardBasis i = planeBasis i :=
  EuclideanSpace.basisFun_apply (Fin 2) ℝ i

def fixedImmersion := ImmersionThreeDimensionalBridge.toFixed (surfaceC2Immersion S)

theorem differentialChart_apply_frame (c : M) {y : Plane}
    (hy : y ∈ (extChartAt I c).target) (v : Plane) :
    ambientDifferentialChart (fixedImmersion S) c y v =
      positionDifferential S ((extChartAt I c).symm y)
        (chartFrameFib I c ((extChartAt I c).symm y) v) := by
  let q := (extChartAt I c).symm y
  have hq : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  unfold ambientDifferentialChart ambientDifferentialInCoordinates
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, chartFrameFib,
    positionDifferential, fixedImmersion, surfaceC2Immersion]
  change (1 : Ambient →L[ℝ] Ambient)
      (positionDifferential S q ((trivializationAt Plane (TangentSpace I) c).symmL ℝ q v)) =
    positionDifferential S q (chartFrame I c q v)
  rw [one_apply_eq_self]
  congr 1
  exact (DFunLike.congr_fun (chartFrame_eq_symmL I hq) v).symm

theorem challenge_chartMetric_eq (c : M) {y : Plane}
    (hy : y ∈ ClosableManifold.chartU I c) :
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨(surfaceMetric S).toRiemannianMetric⟩
    Palomar.Paper1.chartMetric S.position c y =
      SteklovLean.chartGram I standardBasis c ((extChartAt I c).symm y) := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨(surfaceMetric S).toRiemannianMetric⟩
  have hD := ambientDifferentialChart_eq_fderivWithin_of_mem_target (fixedImmersion S) c hy.1
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy.2)] at hD
  ext i j
  rw [SteklovLean.chartGram_apply]
  change inner ℝ (fderiv ℝ (S.position ∘ (extChartAt I c).symm) y (planeBasis i))
      (fderiv ℝ (S.position ∘ (extChartAt I c).symm) y (planeBasis j)) =
    (surfaceMetric S).inner _ (chartFrameFib I c _ (standardBasis i))
      (chartFrameFib I c _ (standardBasis j))
  rw [surfaceMetric_inner]
  have hi := congrArg (fun D ↦ D (planeBasis i)) hD
  have hj := congrArg (fun D ↦ D (planeBasis j)) hD
  change ambientDifferentialChart (fixedImmersion S) c y (planeBasis i) =
    fderiv ℝ (S.position ∘ (extChartAt I c).symm) y (planeBasis i) at hi
  change ambientDifferentialChart (fixedImmersion S) c y (planeBasis j) =
    fderiv ℝ (S.position ∘ (extChartAt I c).symm) y (planeBasis j) at hj
  rw [← hi, ← hj, differentialChart_apply_frame S c hy.1,
    differentialChart_apply_frame S c hy.1]
  simp [standardBasis, planeBasis, positionDifferential, EuclideanSpace.basisFun_apply]
  rfl

theorem challenge_chartMetric_det_pos (c : M) {y : Plane}
    (hy : y ∈ ClosableManifold.chartU I c) :
    0 < (Palomar.Paper1.chartMetric S.position c y).det := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨(surfaceMetric S).toRiemannianMetric⟩
  rw [challenge_chartMetric_eq S c hy]
  exact det_chartGram_pos I standardBasis ((extChartAt I c).map_target hy.1)

end Palomar.Paper1.Bridge
