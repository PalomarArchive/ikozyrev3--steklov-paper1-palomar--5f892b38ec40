module

public import SteklovLean.PlanarDivergenceProduct

@[expose] public section

/-! # Exact exponential conjugation of the physical divergence operator

The identity is proved for arbitrary C1 matrix coefficients and C2 scalars
on an open set. It is a differential identity, not a Carleman estimate.
-/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarExponentialConjugation

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct

/-- The literal exponentially conjugated operator. -/
def conjugated (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) (x : Plane) : ℝ :=
  Real.exp (τ * φ x) * divergence A (fun y ↦ Real.exp (-τ * φ y) * v y) x

/-- The exact lower-order terms created by multiplication with the negative
exponential weight. Coefficient derivatives stay inside L(phi) and L(v). -/
theorem divergence_weighted {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 2 φ U) (hv : ContDiffOn ℝ 2 v U)
    (τ : ℝ) {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm) :
    divergence A (fun y ↦ Real.exp (-τ * φ y) * v y) x =
      Real.exp (-τ * φ x) * (divergence A v x - 2 * τ * energy A φ v x +
        (τ ^ 2 * energy A φ φ x - τ * divergence A φ x) * v x) := by
  let f : Plane → ℝ := fun y ↦ -τ * φ y
  have hf : ContDiffOn ℝ 2 f U := contDiffOn_const.mul hφ
  have hφx := (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hfx := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : energy A f f x = τ ^ 2 * energy A φ φ x := by
    simp only [energy, flux, f, fderiv_const_mul hφx (-τ), smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hemix : energy A (fun y ↦ Real.exp (f y)) v x =
      -τ * Real.exp (f x) * energy A φ v x := by
    simp only [energy, fderiv_exp hfx, smul_apply, smul_eq_mul, f,
      fderiv_const_mul hφx (-τ), Fin.sum_univ_two]
    ring
  change divergence A ((fun y ↦ Real.exp (f y)) * v) x = _
  rw [divergence_mul hU hA hf.exp hv hx,
    energy_symm A v (fun y ↦ Real.exp (f y)) x hs, hemix,
    divergence_exp hU hA hf hx, he,
    divergence_const_mul hU hA hφ (-τ) hx]
  dsimp only [f]
  ring

/-- Exact conjugation formula with the true variable-coefficient operator. -/
theorem conjugated_eq {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 2 φ U) (hv : ContDiffOn ℝ 2 v U)
    (τ : ℝ) {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm) :
    conjugated A φ v τ x = divergence A v x - 2 * τ * energy A φ v x +
      (τ ^ 2 * energy A φ φ x - τ * divergence A φ x) * v x := by
  rw [conjugated, divergence_weighted hU hA hφ hv τ hx hs, ← mul_assoc, ← Real.exp_add]
  have hcancel : τ * φ x + -τ * φ x = 0 := by ring
  rw [hcancel, Real.exp_zero, one_mul]

/-- The second-order part used in the weighted energy decomposition. -/
def secondOrderPart (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) (x : Plane) : ℝ :=
  divergence A v x + τ ^ 2 * energy A φ φ x * v x

/-- The first-order transport and divergence correction in the same decomposition. -/
def transportPart (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) (x : Plane) : ℝ :=
  -2 * τ * energy A φ v x - τ * divergence A φ x * v x

/-- The two expressions sum to the literal conjugated differential operator.
Formal adjoint identities and their integral estimates remain separate proofs. -/
theorem conjugated_eq_parts {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 2 φ U) (hv : ContDiffOn ℝ 2 v U)
    (τ : ℝ) {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm) :
    conjugated A φ v τ x = secondOrderPart A φ v τ x + transportPart A φ v τ x := by
  rw [conjugated_eq hU hA hφ hv τ hx hs]
  unfold secondOrderPart transportPart
  ring

/-- Multiplying by the positive exponential exactly inverts the inner weight.
This cancellation needs no regularity assumption on the weight itself. -/
theorem conjugated_exp_mul (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) (x : Plane) :
    conjugated A φ (fun y ↦ Real.exp (τ * φ y) * v y) τ x =
      Real.exp (τ * φ x) * divergence A v x := by
  have heq : (fun y ↦ Real.exp (-τ * φ y) * (Real.exp (τ * φ y) * v y)) = v := by
    funext y
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -τ * φ y + τ * φ y = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  unfold conjugated
  rw [heq]

/-- The exact weighted cutoff error for a solution of the actual equation.
Only derivatives of the cutoff and the solution occur on the right. -/
theorem conjugated_cutoff_solution {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {χ w : Plane → ℝ}
    (φ : Plane → ℝ) (τ : ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hχ : ContDiffOn ℝ 2 χ U) (hw : ContDiffOn ℝ 2 w U)
    {x : Plane} (hx : x ∈ U) (hs : (A x).IsSymm)
    (heq : divergence A w x = 0) :
    conjugated A φ (fun y ↦ Real.exp (τ * φ y) * (χ y * w y)) τ x =
      Real.exp (τ * φ x) * (w x * divergence A χ x + 2 * energy A χ w x) := by
  change conjugated A φ (fun y ↦ Real.exp (τ * φ y) * (χ * w) y) τ x = _
  rw [conjugated_exp_mul A φ (χ * w) τ x,
    divergence_mul hU hA hχ hw hx, heq, energy_symm A w χ x hs]
  ring

end SteklovLean.PlanarExponentialConjugation

/-- info: 'SteklovLean.PlanarExponentialConjugation.conjugated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarExponentialConjugation.conjugated_eq

/-- info: 'SteklovLean.PlanarExponentialConjugation.conjugated_eq_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarExponentialConjugation.conjugated_eq_parts

/-- info: 'SteklovLean.PlanarExponentialConjugation.conjugated_cutoff_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarExponentialConjugation.conjugated_cutoff_solution
