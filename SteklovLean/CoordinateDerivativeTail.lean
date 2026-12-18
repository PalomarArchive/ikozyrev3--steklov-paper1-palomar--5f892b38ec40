module

public import SteklovLean.RegularEndGraph

@[expose] public section

/-! # From coordinate derivative estimates to genuine operator bounds

Each ordered coordinate derivative may have its own constant and eventual
radius. Finiteness of the coordinate words at each order yields an operator
bound on one tail for that order. No common tail for all orders is assumed.
-/
noncomputable section
open Set Filter
open scoped BigOperators RealInnerProductSpace ContDiff
namespace SteklovLean.CoordinateDerivativeTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expand a genuine multilinear map in an orthonormal basis and bound its
operator norm by the sum of the absolute values of its coordinate entries. -/
theorem norm_le_sum_coordinates (b : OrthonormalBasis (Fin 2) ℝ E) (n : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) :
    ‖L‖ ≤ ∑ α : Fin n → Fin 2, ‖L (fun i ↦ b (α i))‖ := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro m
  have heq : L m = ∑ α : Fin n → Fin 2,
      (∏ i, b.repr (m i) (α i)) • L (fun i ↦ b (α i)) := by
    conv_lhs => rw [show m = (fun i ↦ ∑ j, b.repr (m i) j • b j) from
      funext (fun i ↦ (b.sum_repr (m i)).symm)]
    rw [L.map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ L.map_smul_univ _ _
  rw [heq, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro α _
  rw [norm_smul, norm_prod]
  have hp : (∏ i, ‖b.repr (m i) (α i)‖) ≤ ∏ i, ‖m i‖ := by
    apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro i _
    rw [b.repr_apply_apply]
    simpa using norm_inner_le_norm (𝕜 := ℝ) (b (α i)) (m i)
  calc
    _ ≤ (∏ i, ‖m i‖) * ‖L (fun i ↦ b (α i))‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- A finite family of eventual coordinate bounds gives the actual n-th
Fréchet derivative operator estimate on a single exterior tail. -/
theorem exists_operator_tail (b : OrthonormalBasis (Fin 2) ℝ E)
    (g : E → ℝ) (n : ℕ) (R : ℝ)
    (h : ∀ α : Fin n → Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ,
      ∀ x : E, T < ‖x‖ →
        |iteratedFDeriv ℝ n g x (fun i ↦ b (α i))| ≤ C / ‖x‖ ^ (n + 2)) :
    ∃ A S : ℝ, 0 ≤ A ∧ R < S ∧ 1 < S ∧
      ∀ x : E, S < ‖x‖ → ‖iteratedFDeriv ℝ n g x‖ ≤ A / ‖x‖ ^ (n + 2) := by
  classical
  choose C hC T hT using h
  obtain ⟨S₀, hS₀⟩ := (Set.finite_range T).bddAbove
  let S := max (max R 1) S₀ + 1
  have hRS : R < S := by dsimp [S]; linarith [le_max_left R 1, le_max_left (max R 1) S₀]
  have h1S : 1 < S := by dsimp [S]; linarith [le_max_right R 1, le_max_left (max R 1) S₀]
  refine ⟨∑ α, C α, S, Finset.sum_nonneg (fun α _ ↦ hC α), hRS, h1S, ?_⟩
  intro x hx
  apply (norm_le_sum_coordinates b n (iteratedFDeriv ℝ n g x)).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro α _
  rw [Real.norm_eq_abs]
  apply hT α x
  have ht := hS₀ (Set.mem_range_self α)
  dsimp [S] at hx
  linarith [le_max_right (max R 1) S₀]

/-- The value and the true bilinear second derivative satisfy the required
bounds on one common original tail; coordinate thresholds need not agree. -/
theorem exists_value_second_tail (b : OrthonormalBasis (Fin 2) ℝ E)
    (g : E → ℝ) (R : ℝ)
    (h : ∀ n : ℕ, ∀ α : Fin n → Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ,
      ∀ x : E, T < ‖x‖ →
        |iteratedFDeriv ℝ n g x (fun i ↦ b (α i))| ≤ C / ‖x‖ ^ (n + 2)) :
    ∃ S A₀ A₂ : ℝ, R < S ∧ 1 < S ∧ 0 ≤ A₀ ∧ 0 ≤ A₂ ∧
      (∀ x : E, S < ‖x‖ → |g x| ≤ A₀ / ‖x‖ ^ 2) ∧
      (∀ x : E, S < ‖x‖ → ∀ m : Fin 2 → E,
        |iteratedFDeriv ℝ 2 g x m| ≤ A₂ * ‖m 0‖ * ‖m 1‖ / ‖x‖ ^ 4) := by
  obtain ⟨A₀, S₀, hA₀, hRS₀, h1S₀, h₀⟩ := exists_operator_tail b g 0 R (h 0)
  obtain ⟨A₂, S₂, hA₂, hRS₂, h1S₂, h₂⟩ := exists_operator_tail b g 2 R (h 2)
  refine ⟨max S₀ S₂, A₀, A₂, hRS₀.trans_le (le_max_left _ _),
    h1S₀.trans_le (le_max_left _ _), hA₀, hA₂, ?_, ?_⟩
  · intro x hx
    simpa using h₀ x ((le_max_left _ _).trans_lt hx)
  · intro x hx m
    have hb := (iteratedFDeriv ℝ 2 g x).le_mul_prod_of_opNorm_le_of_le
      (h₂ x ((le_max_right _ _).trans_lt hx)) (fun i ↦ le_refl ‖m i‖)
    simpa [Real.norm_eq_abs, Fin.prod_univ_two, mul_div_assoc, div_mul_eq_mul_div,
      mul_assoc] using hb

end SteklovLean.CoordinateDerivativeTail

/-- info: 'SteklovLean.CoordinateDerivativeTail.norm_le_sum_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateDerivativeTail.norm_le_sum_coordinates

/-- info: 'SteklovLean.CoordinateDerivativeTail.exists_operator_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateDerivativeTail.exists_operator_tail

/-- info: 'SteklovLean.CoordinateDerivativeTail.exists_value_second_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateDerivativeTail.exists_value_second_tail
