module

public import SteklovLean.Palomar.Paper1.Bridge.RegularJet

@[expose] public section

/-! The public directional Laplacian is the literal flat complex Laplacian. -/
noncomputable section
set_option autoImplicit false
open InnerProductSpace Set Metric Filter
open scoped ContDiff Topology Laplacian
namespace Palomar.Paper1.Bridge

def regularLaplacian (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun z ↦ fderiv ℝ v z (1 : ℂ)) z (1 : ℂ) +
    fderiv ℝ (fun z ↦ fderiv ℝ v z Complex.I) z Complex.I

theorem laplacian_eq_regularLaplacian {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) : (Δ v) z = regularLaplacian v z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hd (a : ℂ) : fderiv ℝ (fun y ↦ fderiv ℝ v y a) z a =
      fderiv ℝ (fderiv ℝ v) z a a := by
    have hD := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z hD.hasFDerivAt
    have happ := congrArg (fun D : ℂ →L[ℝ] ℝ ↦ D a) h.fderiv
    exact happ
  exact (congrArg₂ (· + ·) (hd 1) (hd Complex.I)).symm

theorem harmonicOn_ball_iff (v : ℂ → ℝ) (R : ℝ) :
    HarmonicOnNhd v (ball 0 R) ↔ ContDiffOn ℝ ∞ v (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, regularLaplacian v z = 0 := by
  constructor
  · intro h
    refine ⟨fun z hz ↦ (HarmonicAt.analyticAt (h z hz)).contDiffAt.contDiffWithinAt, ?_⟩
    intro z hz
    rw [← laplacian_eq_regularLaplacian (h z hz).1]
    exact (h z hz).2.self_of_nhds
  · rintro ⟨hs, hz⟩ z hzin
    have hAt : ContDiffAt ℝ 2 v z :=
      ((hs z hzin).contDiffAt (isOpen_ball.mem_nhds hzin)).of_le (by simp)
    refine ⟨hAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzin] with y hy
    change (Δ v) y = 0
    rw [laplacian_eq_regularLaplacian
      (((hs y hy).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))]
    exact hz y hy

end Palomar.Paper1.Bridge
