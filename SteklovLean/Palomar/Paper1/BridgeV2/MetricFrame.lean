module
public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import SteklovLean.RiemannianVolume
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

theorem inverse_chart_derivative_eq_frame (p : M) {x : Plane}
    (hx : x ∈ (extChartAt I p).target) :
    (mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (range I) x :
      Plane →L[ℝ] Plane) = SteklovLean.chartFrame I p ((extChartAt I p).symm x) := by
  let q := (extChartAt I p).symm x
  have hp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target hx
  have hpc : q ∈ (chartAt (EuclideanHalfSpace 2) p).source := by simpa [extChartAt_source] using hp
  have hqq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  let D : Plane →L[ℝ] Plane := mfderiv I 𝓘(ℝ, Plane) (extChartAt I p) q
  let R : Plane →L[ℝ] Plane := mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (range I) x
  have hD : D = tangentCoordChange I q p q := by
    exact (hasMFDerivAt_extChartAt hpc).mfderiv.trans
      (mfderiv_chartAt_eq_tangentCoordChange hpc)
  have hleft : D.comp (SteklovLean.chartFrame I p q) = ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext
    intro v
    change D (tangentCoordChange I p q q v) = v
    rw [hD, tangentCoordChange_comp (I := I) (w := p) (x := q) (y := p)
      (z := q) ⟨⟨hp,hqq⟩,hp⟩, tangentCoordChange_self (I := I) hp]
  have hright : R.comp D = ContinuousLinearMap.id ℝ Plane := by
    exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hx
  change R = SteklovLean.chartFrame I p q
  apply ContinuousLinearMap.ext
  intro v
  calc
    R v = R ((D.comp (SteklovLean.chartFrame I p q)) v) := by rw [hleft]; rfl
    _ = (R.comp D) (SteklovLean.chartFrame I p q v) := rfl
    _ = SteklovLean.chartFrame I p q v := by rw [hright]; rfl
end Palomar.Paper1.BridgeV2
