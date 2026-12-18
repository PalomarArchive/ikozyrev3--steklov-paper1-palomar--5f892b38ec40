module

public import SteklovLean.PlanarRellichConvexification

@[expose] public section

/-! # Exact parameter dependence of the derivative-of-divergence mixed term

The coefficients through order two and the base phase through order three
suffice. The expansion uses the actual variable-coefficient divergence.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarMixedConvexification

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct
open PlanarRellichConvexification (rderiv_flux_exp_phase)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- The true divergence of the exponential phase. -/
theorem divergence_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (κ : ℝ) {x : Plane} (hx : x ∈ U) :
    divergence A (fun y ↦ Real.exp (κ * ψ y)) x =
      Real.exp (κ * ψ x) * (κ * divergence A ψ x + κ ^ 2 * energy A ψ ψ x) := by
  change (∑ i, rderiv (flux A (fun y ↦ Real.exp (κ * ψ y)) i) i x) = _
  simp_rw [rderiv_flux_exp_phase hU hA hψ κ hx]
  simp only [divergence, energy, rderiv, Fin.sum_univ_two]
  ring

theorem contDiffOn_divergence_one {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) : ContDiffOn ℝ 1 (divergence A ψ) U :=
  ContDiffOn.sum fun i _ ↦
    ((PlanarCarlemanSecondOrder.contDiffOn_flux_two hU hA hψ i).fderiv_of_isOpen hU
      (by norm_num)).clm_apply contDiffOn_const

/-- Exact differentiation of L(exp(kappa psi)); no third derivative of A occurs. -/
theorem rderiv_divergence_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (κ : ℝ) {x : Plane} (hx : x ∈ U) (i : Fin 2) :
    rderiv (divergence A (fun y ↦ Real.exp (κ * ψ y))) i x =
      Real.exp (κ * ψ x) * ((κ ^ 3 * energy A ψ ψ x + κ ^ 2 * divergence A ψ x) * rderiv ψ i x +
        κ * rderiv (divergence A ψ) i x + κ ^ 2 * rderiv (energy A ψ ψ) i x) := by
  have hA1 (i j : Fin 2) := (hA i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hψ2 := hψ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hd := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hrd := ((contDiffOn_divergence_one hU hA hψ).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hqd := ((PlanarCarlemanPotential.contDiffOn_energy hU hA1 hψ2 hψ2).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have heq : divergence A (fun y ↦ Real.exp (κ * ψ y)) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (κ * ψ y) * (κ * divergence A ψ y + κ ^ 2 * energy A ψ ψ y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact divergence_exp_phase hU hA1 hψ2 κ hy
  have hr : DifferentiableAt ℝ (fun y ↦ κ * divergence A ψ y) x := hrd.const_mul κ
  have hq : DifferentiableAt ℝ (fun y ↦ κ ^ 2 * energy A ψ ψ y) x := hqd.const_mul (κ ^ 2)
  have hsum : DifferentiableAt ℝ (fun y ↦ κ * divergence A ψ y + κ ^ 2 * energy A ψ ψ y) x := hr.add hq
  unfold rderiv
  rw [heq.fderiv_eq, fderiv_fun_mul (hd.const_mul κ).exp hsum,
    fderiv_exp (hd.const_mul κ), fderiv_const_mul hd κ,
    fderiv_fun_add hr hq, fderiv_const_mul hrd κ, fderiv_const_mul hqd (κ ^ 2)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The scalar mixed energy has a cubic polynomial dependence on kappa. -/
theorem energy_divergence_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (v : Plane → ℝ) (κ : ℝ) {x : Plane} (hx : x ∈ U) :
    energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x =
      Real.exp (κ * ψ x) * ((κ ^ 3 * energy A ψ ψ x + κ ^ 2 * divergence A ψ x) * energy A ψ v x +
        κ * energy A (divergence A ψ) v x + κ ^ 2 * energy A (energy A ψ ψ) v x) := by
  change (∑ i, rderiv (divergence A (fun y ↦ Real.exp (κ * ψ y))) i x * flux A v i x) = _
  simp_rw [rderiv_divergence_exp_phase hU hA hψ κ hx]
  simp only [energy, rderiv, Fin.sum_univ_two]
  ring

/-- The three coefficient fields are independent of the convexification parameter. -/
def cubicCoefficient (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane → ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  energy A ψ ψ x * flux A ψ j x

def quadraticCoefficient (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane → ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  divergence A ψ x * flux A ψ j x + flux A (energy A ψ ψ) j x

def linearCoefficient (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ψ : Plane → ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  flux A (divergence A ψ) j x

/-- Factoring kappa exp(kappa psi) leaves a quadratic polynomial multiplying
only the actual first derivatives of the scalar. -/
theorem energy_divergence_exp_coefficients {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (v : Plane → ℝ) (κ : ℝ) {x : Plane} (hx : x ∈ U)
    (hs : (A x).IsSymm) :
    energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x =
      κ * Real.exp (κ * ψ x) * ∑ j,
        (κ ^ 2 * cubicCoefficient A ψ j x + κ * quadraticCoefficient A ψ j x + linearCoefficient A ψ j x) *
          rderiv v j x := by
  rw [energy_divergence_exp_phase hU hA hψ v κ hx,
    energy_symm A ψ v x hs, energy_symm A (divergence A ψ) v x hs,
    energy_symm A (energy A ψ ψ) v x hs]
  simp only [cubicCoefficient, quadraticCoefficient, linearCoefficient, energy, rderiv, Fin.sum_univ_two]
  ring

end SteklovLean.PlanarMixedConvexification

/-- info: 'SteklovLean.PlanarMixedConvexification.energy_divergence_exp_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarMixedConvexification.energy_divergence_exp_coefficients
