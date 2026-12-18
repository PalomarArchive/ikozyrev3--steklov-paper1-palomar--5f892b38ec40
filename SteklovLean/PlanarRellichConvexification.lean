module

public import SteklovLean.PlanarCarlemanSecondOrder
public import SteklovLean.PlanarWeightConvexification

@[expose] public section

/-! # Convexification of the first-gradient Rellich contribution

The leading deformation becomes a nonnegative square. Keeping it separate
leaves only a first power of the convexification parameter in the remainder.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarRellichConvexification

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarDivergenceProduct
open PlanarRellichStress (deformation coefficientDrift)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- The exact coefficient-gradient field of an exponential phase. -/
theorem flux_exp_phase {ψ : Plane → ℝ} {x : Plane} (hψ : DifferentiableAt ℝ ψ x)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (i : Fin 2) :
    flux A (fun y ↦ Real.exp (κ * ψ y)) i x =
      κ * Real.exp (κ * ψ x) * flux A ψ i x := by
  simp only [flux, fderiv_exp (hψ.const_mul κ), fderiv_const_mul hψ κ,
    smul_smul, smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Differentiating the physical multiplier retains its original derivative. -/
theorem rderiv_flux_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (κ : ℝ) {x : Plane} (hx : x ∈ U) (i k : Fin 2) :
    rderiv (flux A (fun y ↦ Real.exp (κ * ψ y)) k) i x =
      κ ^ 2 * Real.exp (κ * ψ x) * rderiv ψ i x * flux A ψ k x +
        κ * Real.exp (κ * ψ x) * rderiv (flux A ψ k) i x := by
  have hψd := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hFd := ((contDiffOn_flux hU hA hψ k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have heq : flux A (fun y ↦ Real.exp (κ * ψ y)) k =ᶠ[𝓝 x]
      fun y ↦ κ * Real.exp (κ * ψ y) * flux A ψ k y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact flux_exp_phase ((hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) A κ k
  unfold rderiv
  rw [heq.fderiv_eq, fderiv_fun_mul ((hψd.const_mul κ).exp.const_mul κ) hFd,
    fderiv_const_mul (hψd.const_mul κ).exp κ, fderiv_exp (hψd.const_mul κ),
    fderiv_const_mul hψd κ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The leading deformation term is the square of the physical energy pairing. -/
theorem deformation_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (v : Plane → ℝ) (κ : ℝ)
    {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm) :
    deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x =
      κ ^ 2 * Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2 +
        κ * Real.exp (κ * ψ x) * deformation A (flux A ψ) v x := by
  unfold deformation
  simp_rw [rderiv_flux_exp_phase hU hA hψ κ hx]
  simp only [energy, flux, rderiv, Fin.sum_univ_two]
  have hs10 : A x 1 0 = A x 0 1 := hs.apply 0 1
  rw [hs10]
  ring

/-- The coefficient drift scales with only one power of the parameter. -/
theorem coefficientDrift_exp_phase {ψ : Plane → ℝ} {x : Plane}
    (hψ : DifferentiableAt ℝ ψ x) (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → ℝ) (κ : ℝ) :
    coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x =
      κ * Real.exp (κ * ψ x) * coefficientDrift A (flux A ψ) v x := by
  unfold coefficientDrift
  simp_rw [flux_exp_phase hψ]
  simp only [Fin.sum_univ_two]
  ring

/-- Exact separation of the favorable square from the base-phase remainder. -/
theorem rellich_exp_phase {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (v : Plane → ℝ) (κ : ℝ)
    {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm) :
    2 * deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x -
      coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x =
      2 * κ ^ 2 * Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2 +
        κ * Real.exp (κ * ψ x) *
          (2 * deformation A (flux A ψ) v x - coefficientDrift A (flux A ψ) v x) := by
  rw [deformation_exp_phase hU hA hψ v κ hx hs,
    coefficientDrift_exp_phase ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) A v κ]
  ring

end SteklovLean.PlanarRellichConvexification

/-- info: 'SteklovLean.PlanarRellichConvexification.rellich_exp_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichConvexification.rellich_exp_phase
