module

public import SteklovLean.PlanarZeroExtensionEquation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Product and exponential rules for the actual variable-coefficient divergence

All derivatives concern the literal matrix-gradient flux on an open domain.
These rules retain the coefficient derivatives inside the original operator.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarDivergenceProduct

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion
open PlanarZeroExtensionEquation (divergence)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- The coefficient-gradient pairing in the physical planar basis. -/
def energy (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (f g : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, fderiv ℝ f x (b i) * flux A g i x

theorem energy_symm (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (f g : Plane → ℝ) (x : Plane) (hA : (A x).IsSymm) :
    energy A f g x = energy A g f x := by
  have hs : A x 1 0 = A x 0 1 := hA.apply 0 1
  simp only [energy, flux, Fin.sum_univ_two, hs]
  ring

theorem contDiffOn_flux {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) (i : Fin 2) : ContDiffOn ℝ 1 (flux A f i) U :=
  ContDiffOn.sum fun j _ ↦ (hA i j).mul
    ((hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)

/-- The full product rule; no coefficient symmetry is needed in this form. -/
theorem divergence_mul {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    {x : Plane} (hx : x ∈ U) :
    divergence A (f * g) x = f x * divergence A g x + g x * divergence A f x +
      energy A f g x + energy A g f x := by
  have hfx := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgx := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hflux (i : Fin 2) : flux A (f * g) i =ᶠ[𝓝 x] f * flux A g i + g * flux A f i := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hgy := (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    simp only [flux, fderiv_mul hfy hgy, add_apply,
      smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Fin.sum_univ_two]
    ring
  have hrow (i : Fin 2) : fderiv ℝ (flux A (f * g) i) x (b i) =
      f x * fderiv ℝ (flux A g i) x (b i) +
      fderiv ℝ f x (b i) * flux A g i x +
      g x * fderiv ℝ (flux A f i) x (b i) +
      fderiv ℝ g x (b i) * flux A f i x := by
    have hF := ((contDiffOn_flux hU hA hf i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hG := ((contDiffOn_flux hU hA hg i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    rw [(hflux i).fderiv_eq, fderiv_add (hfx.mul hG) (hgx.mul hF),
      fderiv_mul hfx hG, fderiv_mul hgx hF]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  unfold divergence
  simp_rw [hrow]
  simp only [energy, Fin.sum_univ_two]
  ring

/-- Constant scalar multiplication commutes with the actual divergence. -/
theorem divergence_const_mul {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) (c : ℝ) {x : Plane} (hx : x ∈ U) :
    divergence A (fun y ↦ c * f y) x = c * divergence A f x := by
  have hflux (i : Fin 2) : flux A (fun y ↦ c * f y) i =ᶠ[𝓝 x] fun y ↦ c * flux A f i y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [flux, fderiv_const_mul ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) c]
    simp only [smul_apply, smul_eq_mul, flux, Fin.sum_univ_two]
    ring
  unfold divergence
  simp only [Fin.sum_univ_two]
  rw [(hflux 0).fderiv_eq, (hflux 1).fderiv_eq,
    fderiv_const_mul (((contDiffOn_flux hU hA hf 0).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) c,
    fderiv_const_mul (((contDiffOn_flux hU hA hf 1).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) c]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Exponentiation introduces the true coefficient-gradient energy term. -/
theorem divergence_exp {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) {x : Plane} (hx : x ∈ U) :
    divergence A (fun y ↦ Real.exp (f y)) x =
      Real.exp (f x) * (divergence A f x + energy A f f x) := by
  have hfx := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hflux (i : Fin 2) : flux A (fun y ↦ Real.exp (f y)) i =ᶠ[𝓝 x]
      fun y ↦ Real.exp (f y) * flux A f i y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [flux, fderiv_exp ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))]
    simp only [smul_apply, smul_eq_mul, flux, Fin.sum_univ_two]
    ring
  have hrow (i : Fin 2) : fderiv ℝ (flux A (fun y ↦ Real.exp (f y)) i) x (b i) =
      Real.exp (f x) * (fderiv ℝ (flux A f i) x (b i) + fderiv ℝ f x (b i) * flux A f i x) := by
    rw [(hflux i).fderiv_eq, fderiv_fun_mul hfx.exp
      (((contDiffOn_flux hU hA hf i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)),
      fderiv_exp hfx]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  unfold divergence
  simp_rw [hrow]
  simp only [energy, Fin.sum_univ_two]
  ring

end SteklovLean.PlanarDivergenceProduct

/-- info: 'SteklovLean.PlanarDivergenceProduct.divergence_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarDivergenceProduct.divergence_mul

/-- info: 'SteklovLean.PlanarDivergenceProduct.divergence_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarDivergenceProduct.divergence_exp
