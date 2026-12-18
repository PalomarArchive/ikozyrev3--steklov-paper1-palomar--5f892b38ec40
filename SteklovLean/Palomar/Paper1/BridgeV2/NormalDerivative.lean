module
public import SteklovLean.Palomar.Paper1.BridgeV2.Metric
public import SteklovLean.RiemannianChartConormalUnique
public import SteklovLean.ConformalSmoothNormalTrace
import all Mathlib.Basic.Real.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Module
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
def physicalConormal (p : M) : TangentSpace I p :=
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
  RiemannianChartConormal.conormal I basis2 p p

theorem trivialization_self (p : M) (v : TangentSpace I p) :
    (trivializationAt Plane (TangentSpace I) p).continuousLinearMapAt ℝ p v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source (EuclideanHalfSpace 2) p),
    mfderiv_extChartAt_self]
  rfl

theorem axis_self (p : M) (i : Fin 2) :
    ImmersionChartConormal.axis (I := I) basis2 p i p = planeBasis i := by
  unfold ImmersionChartConormal.axis
  rw [← chartFrame_eq_symmL I (mem_chart_source (EuclideanHalfSpace 2) p)]
  change chartFrame I p p (basis2 i) = planeBasis i
  rw [chartFrame_center,ContinuousLinearMap.id_apply,basis2_apply]

theorem physicalConormal_isConormal (p : Boundary (M := M)) :
    V2.IsConormal G p (physicalConormal G p) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
  have hp := mem_chart_source (EuclideanHalfSpace 2) (p : M)
  refine ⟨?_,?_,?_⟩
  · exact RiemannianChartConormal.conormal_unit I basis2 (p : M) (p : M) hp
  · intro w hw
    rw [mfderiv_extChartAt_self] at hw
    change (show Plane from w) 0 = 0 at hw
    have h := RiemannianChartConormal.conormal_orthogonal_tangent I basis2 (p : M) (p : M) hp
      (show Plane from w) hw
    have he : chartFrameFib I (p : M) p (show Plane from w) = w := by
      simp only [chartFrameFib,chartFrame_center,ContinuousLinearMap.id_apply]
    rw [he] at h
    exact h
  · rw [mfderiv_extChartAt_self]
    change (show Plane from physicalConormal G p) 0 < 0
    have h := RiemannianChartConormal.conormal_outward I basis2 (p : M) (p : M) hp
    rw [trivialization_self] at h
    exact h

theorem isConormal_iff (p : Boundary (M := M)) (v : TangentSpace I (p : M)) :
    V2.IsConormal G p v ↔ v = physicalConormal G p := by
  constructor
  · rintro ⟨hu,ho,hn⟩
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
    apply RiemannianChartConormalUnique.eq_conormal_of_unit_orthogonal_outward
      basis2 (p : M) p (mem_chart_source (EuclideanHalfSpace 2) (p : M)) v hu
    · rw [axis_self]
      exact ho (planeBasis 1) (by rw [mfderiv_extChartAt_self]; rfl)
    · rw [trivialization_self]
      rw [mfderiv_extChartAt_self] at hn
      change (show Plane from v) 0 < 0 at hn
      exact hn
  · intro h
    rw [h]
    exact physicalConormal_isConormal G p

theorem hasNormal_iff_conormal (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) :
    V2.HasNormal G u p a ↔ mfderiv I 𝓘(ℝ, ℝ) u p (physicalConormal G p) = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    rw [(isConormal_iff G p v).mp hv] at ha
    exact ha
  · intro h
    exact ⟨physicalConormal G p,physicalConormal_isConormal G p,h⟩
theorem basis2_eq_halfSpaceBasis : basis2 = FullChartAffineWeakJet.halfSpaceBasis
    (ContinuousLinearEquiv.refl ℝ Plane) := by
  ext i : 1
  rw [basis2_apply]
  exact (FullChartAffineWeakJet.halfSpaceBasis_image (ContinuousLinearEquiv.refl ℝ Plane) i).symm

theorem hasNormal_iff_normalDerivative (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) :
    V2.HasNormal G u p a ↔
      ConformalSmoothNormalTrace.normalDerivative (nativeMetric G.metric) u p = a := by
  rw [hasNormal_iff_conormal]
  unfold ConformalSmoothNormalTrace.normalDerivative ConformalSmoothNormalTrace.normalDerivativeRaw
    physicalConormal
  rw [basis2_eq_halfSpaceBasis]
  rfl
end Palomar.Paper1.BridgeV2
