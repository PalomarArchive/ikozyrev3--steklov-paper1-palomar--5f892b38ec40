module

public import SteklovLean.BoundedSymmetricPerturbation
public import SteklovLean.PMapSpectral

@[expose] public section

/-!
# Constructing the compact resolvent after a bounded symmetric perturbation

Starting with the existing spectral operator and a lower form bound, we
construct a new two-sided compact resolvent for every bounded symmetric
perturbation. Fredholm's alternative and a strictly positive shifted form
prove invertibility, without a smallness assumption on the perturbation.
The resulting operator has exactly the original domain.
-/

noncomputable section

set_option autoImplicit false

open scoped LinearPMap

namespace SteklovLean.BoundedCompactResolvent

open PMapSpectral BoundedSymmetricPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The bounded factor relating the old resolvent to the new shifted operator. -/
def factor (D : SteklovOperator H) (B : H →L[ℝ] H) (σ : ℝ) : H →L[ℝ] H :=
  1 + (B + (σ - D.lam) • 1).comp D.R

theorem factor_apply (D : SteklovOperator H) (B : H →L[ℝ] H) (σ : ℝ) (x : H) :
    factor D B σ x = x + (B (D.R x) + (σ - D.lam) • D.R x) := rfl

theorem factor_eq_shifted (D : SteklovOperator H) (B : H →L[ℝ] H) (σ : ℝ) (x : H) :
    factor D B σ x = B (D.R x) + D.S ⟨D.R x, D.R_mem x⟩ + σ • D.R x := by
  rw [factor_apply, eq_sub_of_add_eq (D.R_right x), sub_smul]
  abel

theorem factor_apply_shifted (D : SteklovOperator H) (B : H →L[ℝ] H) (σ : ℝ)
    (x : D.S.domain) :
    factor D B σ (D.S x + D.lam • (x : H)) = B (x : H) + D.S x + σ • (x : H) := by
  rw [factor_apply, D.R_left, sub_smul]
  abel

/-- Coercivity rules out the kernel and compactness supplies surjectivity. -/
theorem factor_bijective (D : SteklovOperator H) (B : H →L[ℝ] H) {C : ℝ}
    (hC : D.FormBddBelow C) (σ : ℝ) (hσ : C + ‖B‖ < σ) :
    Function.Bijective (factor D B σ) := by
  have hker (x : H) (hx : factor D B σ x = 0) : x = 0 := by
    rw [factor_eq_shifted] at hx
    let y : D.S.domain := ⟨D.R x, D.R_mem x⟩
    have hb := form_bdd_below_vadd D.S B hC y
    change -(C + ‖B‖) * ‖D.R x‖ ^ 2 ≤
      inner ℝ (B (D.R x) + D.S y) (D.R x) at hb
    have hi := congrArg (fun z : H ↦ inner ℝ z (D.R x)) hx
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at hi
    have hn : ‖D.R x‖ ^ 2 = 0 := by
      change inner ℝ (B (D.R x) + D.S y) (D.R x) + σ * ‖D.R x‖ ^ 2 = 0 at hi
      nlinarith [sq_nonneg ‖D.R x‖]
    have hy : D.R x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    exact D.R_injective (by simpa only [map_zero] using hy)
  let K : H →L[ℝ] H := (-(B + (σ - D.lam) • 1)).comp D.R
  have hK : IsCompactOperator (K : H → H) := by
    simpa only [K, ContinuousLinearMap.coe_comp] using
      D.R_compact.clm_comp (-(B + (σ - D.lam) • (1 : H →L[ℝ] H)))
  have hno : ¬ Module.End.HasEigenvalue (K : Module.End ℝ H) 1 := by
    intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hfix : K x = x := by
      have he := Module.End.mem_eigenspace_iff.mp hx.1
      change K x = (1 : ℝ) • x at he
      simpa only [one_smul] using he
    apply hx.2
    apply hker x
    change -(B (D.R x) + (σ - D.lam) • D.R x) = x at hfix
    rw [factor_apply]
    calc
      _ = -(B (D.R x) + (σ - D.lam) • D.R x) +
          (B (D.R x) + (σ - D.lam) • D.R x) := by rw [hfix]
      _ = 0 := neg_add_cancel _
  have hres := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet hK
    (one_ne_zero : (1 : ℝ) ≠ 0)).resolve_left hno
  have hunit : IsUnit (1 - K) := by
    simpa only [_root_.spectrum.mem_resolventSet_iff, map_one] using hres
  have heq : (1 - K : H →L[ℝ] H) = factor D B σ := by
    ext x
    change x - -(B (D.R x) + (σ - D.lam) • D.R x) =
      x + (B (D.R x) + (σ - D.lam) • D.R x)
    abel
  rw [heq] at hunit
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit

/-- The inverse factor exists for a concrete shift, for every bounded perturbation. -/
def factorEquiv (D : SteklovOperator H) (B : H →L[ℝ] H) {C : ℝ}
    (hC : D.FormBddBelow C) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.ofBijective (factor D B (C + ‖B‖ + 1))
    (LinearMap.ker_eq_bot.mpr (factor_bijective D B hC _ (by linarith)).1)
    (LinearMap.range_eq_top.mpr (factor_bijective D B hC _ (by linarith)).2)

/-- A spectral operator built from the old one, rather than new resolvent assumptions. -/
def perturb (D : SteklovOperator H) (B : H →L[ℝ] H) (hB : IsSelfAdjoint B) {C : ℝ}
    (hC : D.FormBddBelow C) : SteklovOperator H where
  S := B.toLinearMap +ᵥ D.S
  dense_domain := D.dense_domain
  symm := by
    intro x y
    change inner ℝ (B (x : H) + D.S x) (y : H) = inner ℝ (x : H) (B (y : H) + D.S y)
    rw [inner_add_left, inner_add_right, D.symm x y]
    rw [← hB.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
    rw [hB.adjoint_eq]
  lam := C + ‖B‖ + 1
  R := D.R.comp (factorEquiv D B hC).symm.toContinuousLinearMap
  R_compact := D.R_compact.comp_clm _
  R_mem x := D.R_mem ((factorEquiv D B hC).symm x)
  R_right x := by
    change B (D.R ((factorEquiv D B hC).symm x)) +
      D.S ⟨D.R ((factorEquiv D B hC).symm x), _⟩ +
      (C + ‖B‖ + 1) • D.R ((factorEquiv D B hC).symm x) = x
    rw [← factor_eq_shifted]
    exact (factorEquiv D B hC).apply_symm_apply x
  R_left x := by
    change D.R ((factorEquiv D B hC).symm
      (B (x : H) + D.S x + (C + ‖B‖ + 1) • (x : H))) = (x : H)
    rw [← factor_apply_shifted]
    change D.R ((factorEquiv D B hC).symm
      ((factorEquiv D B hC) (D.S x + D.lam • (x : H)))) = (x : H)
    rw [ContinuousLinearEquiv.symm_apply_apply, D.R_left]

@[simp] theorem perturb_domain (D : SteklovOperator H) (B : H →L[ℝ] H)
    (hB : IsSelfAdjoint B) {C : ℝ} (hC : D.FormBddBelow C) :
    (perturb D B hB hC).S.domain = D.S.domain := rfl

theorem perturb_formBddBelow (D : SteklovOperator H) (B : H →L[ℝ] H)
    (hB : IsSelfAdjoint B) {C : ℝ} (hC : D.FormBddBelow C) :
    (perturb D B hB hC).FormBddBelow (C + ‖B‖) :=
  form_bdd_below_vadd D.S B hC

end SteklovLean.BoundedCompactResolvent

/-- info: 'SteklovLean.BoundedCompactResolvent.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedCompactResolvent.perturb
