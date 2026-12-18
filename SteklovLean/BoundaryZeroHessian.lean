module

public import SteklovLean.HalfBallScalarExtension
public import SteklovLean.FlatZeroExtension

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.BoundaryZeroHessian
open PlanarFluxReflection

/-- Vanishing of the full first jet on a flat boundary annihilates the
entire tangential column of the second derivative. -/
theorem tangent_column_zero {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U)
    (hzero : ∀ y ∈ U, y.1 = 0 → fderiv ℝ f y = 0)
    {z : Plane} (hz : z ∈ U) (hz0 : z.1 = 0) :
    fderiv ℝ (fderiv ℝ f) z (0, 1) = 0 := by
  let L : ℝ →L[ℝ] Plane := (1 : ℝ →L[ℝ] ℝ).smulRight (0, 1)
  let γ : ℝ → Plane := fun t ↦ z + L t
  have hγ : HasFDerivAt γ L 0 := by
    have h := (hasFDerivAt_const z (0 : ℝ)).add L.hasFDerivAt
    change HasFDerivAt γ (0 + L) 0 at h
    simpa only [zero_add] using h
  have hγ0 : γ 0 = z := by simp [γ]
  have hd := ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have hd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (γ 0) := hγ0.symm ▸ hd.hasFDerivAt
  have hcomp := hd'.comp (0 : ℝ) hγ
  have he : (fun t ↦ fderiv ℝ f (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ ↦ (0 : Plane →L[ℝ] ℝ)) := by
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ.continuousAt (hγ0 ▸ hU.mem_nhds hz)
    filter_upwards [hn] with t ht
    exact hzero _ ht (by simp [γ, L, hz0])
  have heD := he.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fderiv ℝ f ∘ γ) 0 = fderiv ℝ (fun _ : ℝ ↦ (0 : Plane →L[ℝ] ℝ)) 0 at heD
  rw [hcomp.fderiv] at heD
  simp only [fderiv_fun_const] at heD
  have h := DFunLike.congr_fun heD 1
  simpa [L] using h

/-- A nonzero normal principal coefficient and the scalar elliptic equation
force the remaining second derivative to vanish at zero Cauchy data. -/
theorem hessian_zero {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U)
    (hzero : ∀ y ∈ U, y.1 = 0 → fderiv ℝ f y = 0)
    {z : Plane} (hz : z ∈ U) (hz0 : z.1 = 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A 0 0 ≠ 0)
    (hPDE : (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) z
      (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) = 0) :
    fderiv ℝ (fderiv ℝ f) z = 0 := by
  let H := fderiv ℝ (fderiv ℝ f) z
  have ht : H (0, 1) = 0 := tangent_column_zero hU hf hzero hz hz0
  have hs := (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by norm_num)
  have hm : H (1, 0) (0, 1) = 0 := by
    rw [hs (1, 0) (0, 1)]
    exact DFunLike.congr_fun ht (1, 0)
  change (∑ i, ∑ j, A i j * H (Module.Basis.finTwoProd ℝ i)
    (Module.Basis.finTwoProd ℝ j)) = 0 at hPDE
  have hn : H (1, 0) (1, 0) = 0 := by
    have h : A 0 0 * H (1, 0) (1, 0) = 0 := by
      simpa only [Fin.sum_univ_two, Module.Basis.finTwoProd_zero,
        Module.Basis.finTwoProd_one, ht, hm, zero_apply,
        mul_zero, add_zero] using hPDE
    exact (mul_eq_zero.mp h).resolve_left hA
  have hlin : H.toLinearMap = 0 := by
    apply (Module.Basis.finTwoProd ℝ).ext
    intro i
    fin_cases i
    · change H (Module.Basis.finTwoProd ℝ 0) = 0
      rw [Module.Basis.finTwoProd_zero]
      have hrow : (H (1, 0)).toLinearMap = 0 := by
        apply (Module.Basis.finTwoProd ℝ).ext
        intro j
        fin_cases j
        · simpa using hn
        · simpa using hm
      exact DFunLike.ext _ _ (fun w ↦ DFunLike.congr_fun hrow w)
    · simpa using ht
  exact DFunLike.ext _ _ (fun w ↦ DFunLike.congr_fun hlin w)

/-- Zero Cauchy data and the elliptic principal equation supply the complete
zero second jet needed for C2 extension by zero. -/
theorem contDiffOn_zero_extension {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U)
    (hzero : ∀ z ∈ U, z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ z ∈ U, z.1 = 0 → A z 0 0 ≠ 0)
    (hPDE : ∀ z ∈ U, z.1 = 0 → (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z
      (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) = 0) :
    ContDiffOn ℝ 2 (FlatZeroExtension.extend f) U := by
  apply FlatZeroExtension.contDiffOn_two hU hf
  intro z hz hz0
  exact ⟨(hzero z hz hz0).1, (hzero z hz hz0).2,
    hessian_zero hU hf (fun y hy hy0 ↦ (hzero y hy hy0).2) hz hz0 (A z)
      (hA z hz hz0) (hPDE z hz hz0)⟩

end SteklovLean.BoundaryZeroHessian

/-- info: 'SteklovLean.BoundaryZeroHessian.tangent_column_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryZeroHessian.tangent_column_zero

/-- info: 'SteklovLean.BoundaryZeroHessian.hessian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryZeroHessian.hessian_zero

/-- info: 'SteklovLean.BoundaryZeroHessian.contDiffOn_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryZeroHessian.contDiffOn_zero_extension
