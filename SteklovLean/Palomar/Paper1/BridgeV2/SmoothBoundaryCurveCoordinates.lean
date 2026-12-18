module
public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothCurveCoordinate
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryCurves
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

theorem exists_smooth_boundary_curve_coordinate
    (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) (hγ : V2.RegularCurve γ)
    {t : ℝ} (ht : t ∈ γ.source) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      t ∈ Q.source ∧ Q t = 0 ∧ Q.source ⊆ γ.source ∧
      (∀ s ∈ Q.source, ContDiffAt ℝ ∞ Q s) ∧
      (∀ y ∈ Q.target, ContDiffAt ℝ ∞ Q.symm y) ∧
      (∀ s ∈ Q.source, (extChartAt I (γ t : M)).symm
        ((extChartAt I (γ t : M) (γ t : M)) +
          Q s • EuclideanSpace.single (1 : Fin 2) 1) = (γ s : M)) ∧
      (∀ y ∈ Q.target, (extChartAt I (γ t : M) (γ t : M)) +
        y • EuclideanSpace.single (1 : Fin 2) 1 ∈ (extChartAt I (γ t : M)).target) := by
  let β : ℝ → M := fun s ↦ γ s
  have hβ (s : ℝ) (hs : s ∈ γ.source) : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ β s :=
    (hγ.1 s hs).contMDiffAt (γ.open_source.mem_nhds hs)
  have hv (s : ℝ) (hs : s ∈ γ.source) : mfderiv 𝓘(ℝ,ℝ) I β s 1 ≠ 0 := by
    intro hz
    apply hγ.2 s hs
    exact (tangentSpaceCast I _ _).injective (hz.trans (map_zero _).symm)
  obtain ⟨Q,hQ,htQ,hQt,hlocal,htarget⟩ :=
    Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates.exists_curve_chart_coordinate β t
      ((hβ t ht).of_le (by simp)) (hv t ht) (boundaryCurve_normal γ hγ ht)
      (fun s ↦ s ∈ γ.source) (γ.open_source.mem_nhds ht)
  let F : ℝ → Plane := extChartAt I (β t) ∘ β
  have hp (s : ℝ) (hs : s ∈ Q.source) : β s ∈ (extChartAt I (β t)).source := by
    rw [← (hlocal s hs).2.2]
    exact (extChartAt I (β t)).map_target (htarget _ (Q.map_source hs))
  have hc (s : ℝ) (hs : s ∈ Q.source) : ContMDiffAt I 𝓘(ℝ,Plane) ∞
      (extChartAt I (β t)) (β s) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp s hs)
  have hF (s : ℝ) (hs : s ∈ Q.source) : ContDiffAt ℝ ∞ F s :=
    ((hc s hs).comp s (hβ s (hlocal s hs).1)).contDiffAt
  have hsmooth (s : ℝ) (hs : s ∈ Q.source) : ContDiffAt ℝ ∞ Q s := by
    rw [hQ]
    exact (((EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp s
      (hF s hs)).sub contDiffAt_const)
  have hderiv (s : ℝ) (hs : s ∈ Q.source) : deriv Q s ≠ 0 := by
    have hi := isInvertible_mfderiv_extChartAt (I := I) (x := β t) (y := β s) (hp s hs)
    have he := DFunLike.congr_fun (mfderiv_comp s
      ((hc s hs).mdifferentiableAt (by simp))
      ((hβ s (hlocal s hs).1).mdifferentiableAt (by simp))) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at he
    change deriv F s = mfderiv I 𝓘(ℝ,Plane) (extChartAt I (β t)) (β s)
      (mfderiv 𝓘(ℝ,ℝ) I β s 1) at he
    have hfr : deriv F s ≠ 0 := by
      intro hz
      have H := congrArg (mfderiv I 𝓘(ℝ,Plane) (extChartAt I (β t)) (β s)).inverse he
      rw [hz,map_zero,hi.inverse_apply_self] at H
      exact hv s (hlocal s hs).1 H.symm
    have hn : (fun r ↦ F r 0) =ᶠ[𝓝 s] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Q.open_source.mem_nhds hs] with r hr
      have hline := (extChartAt I (β t)).right_inv (htarget _ (Q.map_source hr))
      rw [(hlocal r hr).2.2] at hline
      have H := congrArg (fun x : Plane ↦ x 0) hline
      have hz := (boundaryCurve_normal γ hγ ht).self_of_nhds
      have H' : F r 0 = F t 0 := by simpa [F,β] using H
      exact H'.trans hz
    rw [hQ,deriv_sub_const]
    exact Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates.tangential_deriv_ne_zero F s
      ((hF s hs).of_le (by simp)) hfr hn
  refine ⟨Q,htQ,hQt,fun s hs ↦ (hlocal s hs).1,hsmooth,?_,
    fun s hs ↦ (hlocal s hs).2.2,htarget⟩
  intro y hy
  exact Q.contDiffAt_symm_deriv (hderiv _ (Q.map_target hy)) hy
    ((hsmooth _ (Q.map_target hy)).differentiableAt (by simp)).hasDerivAt
    (hsmooth _ (Q.map_target hy))
end Palomar.Paper1.BridgeV2
