module
public import SteklovLean.Palomar.Paper1.Bridge.BoundaryCurveCoordinates
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace Palomar.Paper1.BridgeV2

theorem exists_smooth_centered_coordinate
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hn : ∀ s ∈ U, F s 0 = 0)
    (hr : ∀ s ∈ U, deriv F s ≠ 0) {t : ℝ} (ht : t ∈ U) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      (Q : ℝ → ℝ) = (fun s ↦ F s 1 - F t 1) ∧ t ∈ Q.source ∧ Q t = 0 ∧
      Q.source ⊆ U ∧ (∀ s ∈ Q.source, ContDiffAt ℝ ∞ Q s) ∧
      (∀ y ∈ Q.target, ContDiffAt ℝ ∞ Q.symm y) := by
  have hc {s : ℝ} (hs : s ∈ U) : ContDiffAt ℝ ∞ F s :=
    (hF s hs).contDiffAt (hU.mem_nhds hs)
  have hz {s : ℝ} (hs : s ∈ U) :
      (fun r ↦ F r 0) =ᶠ[𝓝 s] (fun _ ↦ (0 : ℝ)) :=
    Filter.mem_of_superset (hU.mem_nhds hs) (fun r hr ↦ hn r hr)
  obtain ⟨Q,hQ,htQ,hQt,hlocal⟩ :=
    Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates.exists_centered_coordinate F t
      ((hc ht).of_le (by simp)) (hr t ht) (hz ht) (fun s ↦ s ∈ U) (hU.mem_nhds ht)
  have hsmooth (s : ℝ) (hs : s ∈ Q.source) : ContDiffAt ℝ ∞ Q s := by
    rw [hQ]
    exact (((EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp s
      (hc (hlocal s hs).1)).sub contDiffAt_const)
  have hderiv (s : ℝ) (hs : s ∈ Q.source) : deriv Q s ≠ 0 := by
    rw [hQ,deriv_sub_const]
    exact Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates.tangential_deriv_ne_zero F s
      ((hc (hlocal s hs).1).of_le (by simp)) (hr s (hlocal s hs).1) (hz (hlocal s hs).1)
  refine ⟨Q,hQ,htQ,hQt,fun s hs ↦ (hlocal s hs).1,hsmooth,?_⟩
  intro y hy
  exact Q.contDiffAt_symm_deriv (hderiv _ (Q.map_target hy)) hy
    ((hsmooth _ (Q.map_target hy)).differentiableAt (by simp)).hasDerivAt
    (hsmooth _ (Q.map_target hy))
end Palomar.Paper1.BridgeV2
