module

public import SteklovLean.PlanarCarlemanPotential
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-! # Exact exponential convexification of the cubic weight coefficient

The derivative of the original coefficient matrix is retained in the remainder.
No constant-coefficient replacement is made.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarWeightConvexification

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarDivergenceProduct
open PlanarCarlemanPotential (contDiffOn_energy)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- Exact cubic coefficient after replacing psi by exp(lambda psi). -/
theorem energy_energy_exp {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (κ : ℝ) {x : Plane} (hx : x ∈ U) :
    let φ := fun y ↦ Real.exp (κ * ψ y)
    energy A (energy A φ φ) φ x =
      κ ^ 3 * (Real.exp (κ * ψ x)) ^ 3 *
        (2 * κ * (energy A ψ ψ x) ^ 2 + energy A (energy A ψ ψ) ψ x) := by
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  let q := energy A ψ ψ
  have hψd {y : Plane} (hy : y ∈ U) : DifferentiableAt ℝ ψ y :=
    (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hφd {y : Plane} (hy : y ∈ U) : DifferentiableAt ℝ φ y :=
    ((hψd hy).const_mul κ).exp
  have hder {y : Plane} (hy : y ∈ U) :
      fderiv ℝ φ y = (κ * φ y) • fderiv ℝ ψ y := by
    dsimp only [φ]
    rw [fderiv_exp ((hψd hy).const_mul κ), fderiv_const_mul (hψd hy) κ, smul_smul]
    rw [mul_comm (Real.exp (κ * ψ y)) κ]
  have hq : ContDiffOn ℝ 1 q U := contDiffOn_energy hU hA hψ hψ
  have hqd := (hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have heq : energy A φ φ =ᶠ[𝓝 x] fun y ↦ κ ^ 2 * (φ y * φ y * q y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [energy, flux, hder hy, smul_apply, smul_eq_mul, q, Fin.sum_univ_two]
    ring
  have hflux (i : Fin 2) : flux A φ i x = κ * φ x * flux A ψ i x := by
    simp only [flux, hder hx, smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hderq : fderiv ℝ (energy A φ φ) x =
      fderiv ℝ (fun y ↦ κ ^ 2 * (φ y * φ y * q y)) x := heq.fderiv_eq
  change (∑ i, fderiv ℝ (energy A φ φ) x (b i) * flux A φ i x) =
    κ ^ 3 * (φ x) ^ 3 * (2 * κ * (q x) ^ 2 + energy A q ψ x)
  have hφsq : DifferentiableAt ℝ (fun y ↦ φ y * φ y) x := (hφd hx).mul (hφd hx)
  have hprod : DifferentiableAt ℝ (fun y ↦ φ y * φ y * q y) x := hφsq.mul hqd
  simp_rw [hderq, fderiv_const_mul hprod (κ ^ 2),
    fderiv_fun_mul hφsq hqd,
    fderiv_fun_mul (hφd hx) (hφd hx), hder hx, hflux]
  simp only [energy, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
  dsimp only [q]
  simp only [energy, Fin.sum_univ_two]
  ring

/-- A pointwise bound for the remainder gives positivity after convexification.
The remainder is the literal derivative of the variable-coefficient energy. -/
theorem energy_energy_exp_pos {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) {κ m B : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    {x : Plane} (hx : x ∈ U) (hq : m ≤ energy A ψ ψ x)
    (hrem : -B ≤ energy A (energy A ψ ψ) ψ x) (hlarge : B < 2 * κ * m ^ 2) :
    0 < energy A (energy A (fun y ↦ Real.exp (κ * ψ y))
      (fun y ↦ Real.exp (κ * ψ y))) (fun y ↦ Real.exp (κ * ψ y)) x := by
  rw [energy_energy_exp hU hA hψ κ hx]
  have hsq : m ^ 2 ≤ (energy A ψ ψ x) ^ 2 := by nlinarith
  have hbr : 0 < 2 * κ * (energy A ψ ψ x) ^ 2 + energy A (energy A ψ ψ) ψ x := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * κ by positivity) (sub_nonneg.mpr hsq)]
  exact mul_pos (mul_pos (pow_pos hκ 3) (pow_pos (Real.exp_pos _) 3)) hbr

/-- Compactness constructs both the convexification parameter and a uniform
positive cubic coefficient from a noncritical base weight. -/
theorem exists_uniform_positive_cubic {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hpos : ∀ x ∈ K, 0 < energy A ψ ψ x) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ energy A (energy A (fun y ↦ Real.exp (κ * ψ y))
        (fun y ↦ Real.exp (κ * ψ y))) (fun y ↦ Real.exp (κ * ψ y)) x := by
  have hq := contDiffOn_energy hU hA hψ hψ
  obtain ⟨m, hm, hqm⟩ := hK.exists_forall_le' (hq.continuousOn.mono hKU) hpos
  have hcubic {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f U) :
      ContinuousOn (energy A (energy A f f) f) U := by
    have h := PlanarTransportIntegration.continuousOn_direction hU
      (fun i ↦ (contDiffOn_flux hU hA hf i).continuousOn)
      (contDiffOn_energy hU hA hf hf)
    have heq : PlanarTransportIntegration.direction (flux A f) (energy A f f) =
        energy A (energy A f f) f := funext fun x ↦ PlanarCarlemanPotential.direction_flux A f _ x
    rwa [heq] at h
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((hcubic hψ).mono hKU)
  obtain ⟨κ, hκ⟩ := exists_gt (max 0 (B / (2 * m ^ 2)))
  have hκpos : 0 < κ := lt_of_le_of_lt (le_max_left _ _) hκ
  have hlarge : B < 2 * κ * m ^ 2 := by
    have hd : 0 < 2 * m ^ 2 := by positivity
    have hdiv : B / (2 * m ^ 2) < κ := lt_of_le_of_lt (le_max_right _ _) hκ
    have hmul := (div_lt_iff₀ hd).mp hdiv
    nlinarith
  have hφ : ContDiffOn ℝ 2 (fun y ↦ Real.exp (κ * ψ y)) U :=
    (contDiffOn_const.mul hψ).exp
  have hp : ∀ x ∈ K, 0 < energy A (energy A (fun y ↦ Real.exp (κ * ψ y))
      (fun y ↦ Real.exp (κ * ψ y))) (fun y ↦ Real.exp (κ * ψ y)) x := by
    intro x hx
    apply energy_energy_exp_pos hU hA hψ hκpos hm (hKU hx) (hqm x hx) ?_ hlarge
    have hb := hB x hx
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).1
  obtain ⟨c, hc, hbound⟩ := hK.exists_forall_le' ((hcubic hφ).mono hKU) hp
  exact ⟨κ, hκpos, c, hc, hbound⟩

/-- A concrete noncritical base phase for the continued positive-definite
coefficient. Its energy is exactly the first diagonal coefficient. -/
theorem energy_neg_fst (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    energy A (fun y ↦ -y.1) (fun y ↦ -y.1) x = A x 0 0 := by
  simp [energy, flux, Fin.sum_univ_two, fderiv_fun_neg, fderiv_fst]

/-- The actual positive-definite matrix constructs a weight with uniformly
positive cubic coefficient on any compact subset, without a supplied bound.
This weight alone is not yet a complete localized Carleman argument. -/
theorem exists_negative_normal_weight {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ energy A (energy A (fun y ↦ Real.exp (κ * (-y.1)))
        (fun y ↦ Real.exp (κ * (-y.1)))) (fun y ↦ Real.exp (κ * (-y.1))) x := by
  apply exists_uniform_positive_cubic hU hK hKU hA (contDiff_fst.neg.contDiffOn)
  intro x hx
  rw [energy_neg_fst]
  exact (hpos x hx).diag_pos

end SteklovLean.PlanarWeightConvexification

/-- info: 'SteklovLean.PlanarWeightConvexification.energy_energy_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightConvexification.energy_energy_exp

/-- info: 'SteklovLean.PlanarWeightConvexification.energy_energy_exp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightConvexification.energy_energy_exp_pos

/-- info: 'SteklovLean.PlanarWeightConvexification.exists_uniform_positive_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightConvexification.exists_uniform_positive_cubic

/-- info: 'SteklovLean.PlanarWeightConvexification.exists_negative_normal_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightConvexification.exists_negative_normal_weight
