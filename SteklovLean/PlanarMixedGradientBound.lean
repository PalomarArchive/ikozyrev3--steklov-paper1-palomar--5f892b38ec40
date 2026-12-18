module

public import SteklovLean.PlanarMixedConvexification
public import SteklovLean.PlanarRellichGradientBound

@[expose] public section

/-! # A mixed-term estimate uniform in the convexification parameter

The actual derivative-of-divergence contribution is bounded by one weighted
gradient term and a scalar error of order kappa^5 exp(kappa psi). The constant
is constructed before both kappa and the scalar jet.
-/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarMixedGradientBound

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct
open PlanarMixedConvexification
open PlanarRellichGradientBound (gradientSq)

/-- C1 scalar regularity suffices for continuity of its flux. -/
theorem continuousOn_flux_one {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) : ContinuousOn (flux A f i) U :=
  continuousOn_finsetSum _ fun j _ ↦ (hA i j).mul
    ((hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)

/-- All six parameter-free mixed coefficients admit one compact-set bound. -/
theorem exists_coefficient_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ∀ j : Fin 2,
      |cubicCoefficient A ψ j x| ≤ B ∧ |quadraticCoefficient A ψ j x| ≤ B ∧
        |linearCoefficient A ψ j x| ≤ B := by
  have hA1 (i j : Fin 2) := (hA i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hψ2 := hψ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hq := PlanarCarlemanPotential.contDiffOn_energy hU hA1 hψ2 hψ2
  have hr := contDiffOn_divergence_one hU hA hψ
  have hW (j : Fin 2) := (contDiffOn_flux hU hA1 hψ2 j).continuousOn
  have hT3 (j : Fin 2) : ContinuousOn (cubicCoefficient A ψ j) U := hq.continuousOn.mul (hW j)
  have hT2 (j : Fin 2) : ContinuousOn (quadraticCoefficient A ψ j) U :=
    (hr.continuousOn.mul (hW j)).add (continuousOn_flux_one hU (fun i j ↦ (hA i j).continuousOn) hq j)
  have hT1 (j : Fin 2) : ContinuousOn (linearCoefficient A ψ j) U :=
    continuousOn_flux_one hU (fun i j ↦ (hA i j).continuousOn) hr j
  have hc : ContinuousOn (fun x ↦ ∑ j, (|cubicCoefficient A ψ j x| +
      |quadraticCoefficient A ψ j x| + |linearCoefficient A ψ j x|)) K :=
    (continuousOn_finsetSum _ fun j _ ↦ ((hT3 j).abs.add (hT2 j).abs).add (hT1 j).abs).mono hKU
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro x hx j
  have hsum := hB x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hsum
  have hrow : |cubicCoefficient A ψ j x| + |quadraticCoefficient A ψ j x| +
      |linearCoefficient A ψ j x| ≤ max 1 B :=
    (Finset.single_le_sum (fun k _ ↦ by positivity) (Finset.mem_univ j)).trans
      (hsum.trans (le_max_right _ _))
  have h3 := abs_nonneg (cubicCoefficient A ψ j x)
  have h2 := abs_nonneg (quadraticCoefficient A ψ j x)
  have h1 := abs_nonneg (linearCoefficient A ψ j x)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Two-coordinate Young inequality with a common coefficient bound. -/
theorem young_two {R : Fin 2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ j, |R j| ≤ M) (t : ℝ) (ξ : Fin 2 → ℝ) :
    -(ξ 0 ^ 2 + ξ 1 ^ 2) - M ^ 2 * t ^ 2 ≤ t * (∑ j, R j * ξ j) := by
  have hsq (j : Fin 2) : R j ^ 2 ≤ M ^ 2 := by
    nlinarith [hR j, sq_abs (R j), abs_nonneg (R j)]
  have h0 := mul_le_mul_of_nonneg_right (hsq 0) (sq_nonneg t)
  have h1 := mul_le_mul_of_nonneg_right (hsq 1) (sq_nonneg t)
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (ξ 0 + t * R 0), sq_nonneg (ξ 1 + t * R 1),
    sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- Bounding the quadratic polynomial does not change its parameter order. -/
theorem abs_polynomial_le {κ B a b c : ℝ} (hκ : 1 ≤ κ) (hB : 0 ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |κ ^ 2 * a + κ * b + c| ≤ 3 * B * κ ^ 2 := by
  have hκ0 : 0 ≤ κ := by linarith
  have hk : κ ≤ κ ^ 2 := by nlinarith
  have h1 : 1 ≤ κ ^ 2 := by nlinarith
  calc
    _ ≤ |κ ^ 2 * a + κ * b| + |c| := abs_add_le _ _
    _ ≤ (|κ ^ 2 * a| + |κ * b|) + |c| := add_le_add (abs_add_le _ _) le_rfl
    _ = κ ^ 2 * |a| + κ * |b| + |c| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg κ), abs_mul, abs_of_nonneg hκ0]
    _ ≤ κ ^ 2 * B + κ * B + B :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg κ))
        (mul_le_mul_of_nonneg_left hb hκ0)) hc
    _ ≤ _ := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hk), mul_nonneg hB (sub_nonneg.mpr h1)]

/-- A constructed bound uniform in kappa >= 1 and in every scalar jet. The
coefficient of the negative gradient term is exactly kappa exp(kappa psi). -/
theorem exists_mixed_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ K, (A x).IsSymm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ v : Plane → ℝ, ∀ x ∈ K,
      -κ * Real.exp (κ * ψ x) * gradientSq v x - C * κ ^ 5 * Real.exp (κ * ψ x) * v x ^ 2 ≤
        v x * energy A (divergence A (fun y ↦ Real.exp (κ * ψ y))) v x := by
  obtain ⟨B, hB, hb⟩ := exists_coefficient_bound hU hK hKU hA hψ
  refine ⟨9 * B ^ 2, by nlinarith, ?_⟩
  intro κ hκ v x hx
  have hB0 : 0 ≤ B := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  let R : Fin 2 → ℝ := fun j ↦ κ ^ 2 * cubicCoefficient A ψ j x +
    κ * quadraticCoefficient A ψ j x + linearCoefficient A ψ j x
  have hR (j : Fin 2) : |R j| ≤ 3 * B * κ ^ 2 :=
    abs_polynomial_le hκ hB0 (hb x hx j).1 (hb x hx j).2.1 (hb x hx j).2.2
  have hy := young_two (show 0 ≤ 3 * B * κ ^ 2 by positivity) hR (v x) (fun j ↦ rderiv v j x)
  have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ κ * Real.exp (κ * ψ x) by positivity)
  rw [energy_divergence_exp_coefficients hU hA hψ v κ (hKU hx) (hs x hx)]
  change -κ * Real.exp (κ * ψ x) * gradientSq v x - 9 * B ^ 2 * κ ^ 5 * Real.exp (κ * ψ x) * v x ^ 2 ≤
    v x * (κ * Real.exp (κ * ψ x) * ∑ j, R j * rderiv v j x)
  dsimp only [gradientSq]
  nlinarith [hm]

end SteklovLean.PlanarMixedGradientBound

/-- info: 'SteklovLean.PlanarMixedGradientBound.exists_mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarMixedGradientBound.exists_mixed_bound
