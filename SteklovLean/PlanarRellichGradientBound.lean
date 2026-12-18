module

public import SteklovLean.PlanarRellichConvexification

@[expose] public section

/-! # Gradient error bounds uniform in the convexification parameter

A compact-set constant controls the base-phase quadratic remainder for every
scalar jet. The exponential phase preserves a favorable square and scales the
remaining error with only kappa exp(kappa psi).
-/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarRellichGradientBound

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarDivergenceProduct
open PlanarRellichStress (deformation coefficientDrift)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- The explicit coordinate gradient size, independent of the product norm. -/
def gradientSq (v : Plane → ℝ) (x : Plane) : ℝ := rderiv v 0 x ^ 2 + rderiv v 1 x ^ 2

/-- The coefficient matrix of the base Rellich quadratic remainder. -/
def remainderMatrix (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (x : Plane) (i j : Fin 2) : ℝ :=
  2 * (∑ k, A x k i * rderiv (V j) k x) -
    ∑ k, V k x * rderiv (fun y ↦ A y i j) k x

theorem remainder_eq (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (v : Plane → ℝ) (x : Plane) :
    2 * deformation A V v x - coefficientDrift A V v x =
      ∑ i, ∑ j, rderiv v i x * remainderMatrix A V x i j * rderiv v j x := by
  simp only [deformation, coefficientDrift, remainderMatrix, flux, rderiv, Fin.sum_univ_two]
  ring

/-- A bound for an arbitrary real 2x2 quadratic form; symmetry is unnecessary. -/
theorem abs_quadratic_le {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hG : ∀ i j, |G i j| ≤ B) (ξ : Fin 2 → ℝ) :
    |∑ i, ∑ j, ξ i * G i j * ξ j| ≤ 4 * B * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  have hp (i j : Fin 2) : |ξ i| * |ξ j| ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
    fin_cases i <;> fin_cases j
    · change |ξ 0| * |ξ 0| ≤ ξ 0 ^ 2 + ξ 1 ^ 2
      nlinarith [sq_abs (ξ 0), sq_nonneg (ξ 1)]
    · change |ξ 0| * |ξ 1| ≤ ξ 0 ^ 2 + ξ 1 ^ 2
      nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), sq_nonneg (ξ 0), sq_nonneg (ξ 1),
        sq_nonneg (|ξ 0| - |ξ 1|)]
    · change |ξ 1| * |ξ 0| ≤ ξ 0 ^ 2 + ξ 1 ^ 2
      nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), sq_nonneg (ξ 0), sq_nonneg (ξ 1),
        sq_nonneg (|ξ 0| - |ξ 1|)]
    · change |ξ 1| * |ξ 1| ≤ ξ 0 ^ 2 + ξ 1 ^ 2
      nlinarith [sq_abs (ξ 1), sq_nonneg (ξ 0)]
  have ht (i j : Fin 2) : |ξ i * G i j * ξ j| ≤ B * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    calc
      _ = |G i j| * (|ξ i| * |ξ j|) := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul (hG i j) (hp i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  calc
    _ ≤ ∑ i, |∑ j, ξ i * G i j * ξ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |ξ i * G i j * ξ j| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, B * (ξ 0 ^ 2 + ξ 1 ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ht i j
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-- Compactness bounds all quadratic forms of a continuous matrix by one
constant, chosen before the vector. Empty compact sets are included. -/
theorem exists_quadratic_bound {K : Set Plane} (hK : IsCompact K)
    {G : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ∀ i j, ContinuousOn (fun x ↦ G x i j) K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      |∑ i, ∑ j, ξ i * G x i j * ξ j| ≤ C * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  have hc : ContinuousOn (fun x ↦ ∑ i, ∑ j, |G x i j|) K :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (hG i j).abs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨4 * max 1 B, by nlinarith [le_max_left (1 : ℝ) B], ?_⟩
  intro x hx ξ
  have hsum : (∑ i, ∑ j, |G x i j|) ≤ B := by
    have h := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact h
  have heach (i j : Fin 2) : |G x i j| ≤ max 1 B := by
    have hij : |G x i j| ≤ ∑ i, ∑ j, |G x i j| :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (G x i j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (G x i j))
          (Finset.mem_univ i))
    exact hij.trans (hsum.trans (le_max_right _ _))
  exact abs_quadratic_le (by positivity) heach ξ

/-- One bound for every scalar jet of the original multiplier field. -/
theorem exists_base_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Plane → ℝ, ∀ x ∈ K,
      |2 * deformation A V v x - coefficientDrift A V v x| ≤ C * gradientSq v x := by
  have hG (i j : Fin 2) : ContinuousOn (fun x ↦ remainderMatrix A V x i j) U :=
    (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦ (hA k i).continuousOn.mul
      (((hV j).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const))).sub
      (continuousOn_finsetSum _ fun k _ ↦ (hV k).continuousOn.mul
        (((hA i j).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const))
  obtain ⟨C, hC, hbound⟩ := exists_quadratic_bound hK (fun i j ↦ (hG i j).mono hKU)
  refine ⟨C, hC, ?_⟩
  intro v x hx
  rw [remainder_eq]
  exact hbound x hx (fun i ↦ rderiv v i x)

/-- The unfavorable gradient constant is independent of both kappa and v.
The favorable square is retained, while the error grows only linearly in kappa
apart from the common positive exponential factor. -/
theorem exists_convexified_bound {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hs : ∀ x ∈ K, (A x).IsSymm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ : ℝ, 0 ≤ κ → ∀ v : Plane → ℝ, ∀ x ∈ K,
      2 * κ ^ 2 * Real.exp (κ * ψ x) * (energy A ψ v x) ^ 2 -
        C * κ * Real.exp (κ * ψ x) * gradientSq v x ≤
      2 * deformation A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x -
        coefficientDrift A (flux A (fun y ↦ Real.exp (κ * ψ y))) v x := by
  obtain ⟨C, hC, hbound⟩ := exists_base_bound hU hK hKU hA (contDiffOn_flux hU hA hψ)
  refine ⟨C, hC, ?_⟩
  intro κ hκ v x hx
  rw [PlanarRellichConvexification.rellich_exp_phase hU hA hψ v κ (hKU hx) (hs x hx)]
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (hbound v x hx)).1
    (show 0 ≤ κ * Real.exp (κ * ψ x) by positivity)
  nlinarith

end SteklovLean.PlanarRellichGradientBound

/-- info: 'SteklovLean.PlanarRellichGradientBound.exists_base_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichGradientBound.exists_base_bound

/-- info: 'SteklovLean.PlanarRellichGradientBound.exists_convexified_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichGradientBound.exists_convexified_bound
