module

public import SteklovLean.PlanarEllipticCoefficientExtension

@[expose] public section

/-! # Quantitative ellipticity on compact subsets of a genuine coefficient domain

The continued matrix need not have determinant one. Its positive determinant
and trace give a uniform two-sided quadratic estimate on every compact set.
-/

noncomputable section
open Set Matrix
open scoped BigOperators

namespace SteklovLean.PlanarUniformEllipticity

/-- The actual real quadratic form of a planar matrix. -/
def quadratic (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, ξ i * A i j * ξ j

theorem quadratic_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (ξ : Fin 2 → ℝ) : 0 ≤ quadratic A ξ := by
  simpa only [quadratic, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_assoc] using hA.posSemidef.dotProduct_mulVec_nonneg ξ

/-- Completion of squares, without a determinant-one assumption. -/
theorem det_mul_norm_sq_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : A.IsSymm) (ξ : Fin 2 → ℝ) :
    A.det * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (A 0 0 + A 1 1) * quadratic A ξ := by
  have hs10 : A 1 0 = A 0 1 := hs.apply 0 1
  simp only [quadratic, det_fin_two, Fin.sum_univ_two, hs10]
  nlinarith [sq_nonneg (A 0 0 * ξ 0 + A 0 1 * ξ 1),
    sq_nonneg (A 0 1 * ξ 0 + A 1 1 * ξ 1)]

/-- Positivity of the quadratic form on the rotated vector bounds it by its trace. -/
theorem quadratic_le_trace_mul_norm_sq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (ξ : Fin 2 → ℝ) :
    quadratic A ξ ≤ (A 0 0 + A 1 1) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  have h := quadratic_nonneg hA ![-ξ 1, ξ 0]
  have hs10 : A 1 0 = A 0 1 := hA.isHermitian.apply 0 1
  simp only [quadratic, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hs10] at h ⊢
  nlinarith

/-- Compactness constructs a common positive ellipticity constant for all
points and all vectors, also for coefficient continuations with variable determinant. -/
theorem on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {A : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) K)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      (C⁻¹ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ quadratic (A x) ξ) ∧
      (quadratic (A x) ξ ≤ C * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
  have htrace : ContinuousOn (fun x ↦ A x 0 0 + A x 1 1) K := (hA 0 0).add (hA 1 1)
  have hdet : ContinuousOn (fun x ↦ (A x).det) K := by
    have h : ContinuousOn (fun x ↦ A x 0 0 * A x 1 1 - A x 0 1 * A x 1 0) K :=
      ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
    simpa only [Matrix.det_fin_two] using h
  have hratio := htrace.div hdet (fun x hx ↦ (hpos x hx).det_pos.ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn htrace
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hratio
  let C := max 1 (max B D)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC, ?_⟩
  intro x hx ξ
  have hT : A x 0 0 + A x 1 1 ≤ C :=
    (le_abs_self _).trans ((hB x hx).trans ((le_max_left B D).trans (le_max_right 1 _)))
  have hR : (A x 0 0 + A x 1 1) / (A x).det ≤ C :=
    (le_abs_self _).trans ((hD x hx).trans ((le_max_right B D).trans (le_max_right 1 _)))
  have hsym : (A x).IsSymm := by
    ext i j
    exact (hpos x hx).isHermitian.apply i j
  have hlow : ξ 0 ^ 2 + ξ 1 ^ 2 ≤
      ((A x 0 0 + A x 1 1) / (A x).det) * quadratic (A x) ξ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (hpos x hx).det_pos).mpr
    simpa only [mul_comm (ξ 0 ^ 2 + ξ 1 ^ 2)] using
      det_mul_norm_sq_le hsym ξ
  constructor
  · have h := hlow.trans (mul_le_mul_of_nonneg_right hR (quadratic_nonneg (hpos x hx) ξ))
    rw [mul_comm C] at h
    have hdiv := (div_le_iff₀ hCp).mpr h
    simpa only [div_eq_mul_inv, mul_comm] using hdiv
  · exact (quadratic_le_trace_mul_norm_sq (hpos x hx) ξ).trans
      (mul_le_mul_of_nonneg_right hT (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end SteklovLean.PlanarUniformEllipticity

/-- info: 'SteklovLean.PlanarUniformEllipticity.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarUniformEllipticity.on_compact
