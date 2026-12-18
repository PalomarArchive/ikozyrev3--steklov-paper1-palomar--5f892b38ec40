module

public import SteklovLean.ConformalNormalizationFamily

@[expose] public section

/-!
# Positive-dimensional normalization families are genuinely non-unique

The affine dimension formula for coordinate-compatible symmetric matrices is
strengthened here to an actual pair of distinct Lagrangian complements.  This
rules out the possibility that a positive-dimensional matrix family merely
parametrizes the same normalization redundantly.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalNormalizationNonuniqueness

open ConformalLagrangianDictionary ConformalNormalizationFamily

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If the prescribed isotropic data have dimension strictly below the
coefficient half-dimension, there are two genuinely distinct compatible
Lagrangian normalizations. -/
theorem normalization_not_unique_of_finrank_lt
    (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V)
    (hdim : Module.finrank ℝ V < Fintype.card I) :
    ∃ L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I),
      IsCompl Q.graph L₁ ∧ IsLagrangian omega L₁ ∧ V ≤ L₁ ∧
      IsCompl Q.graph L₂ ∧ IsLagrangian omega L₂ ∧ V ≤ L₂ ∧ L₁ ≠ L₂ := by
  let A := parameters Q V htrans
  let d := Fintype.card I - Module.finrank ℝ V
  have hd : 0 < d := Nat.sub_pos_of_lt hdim
  have htwo : 2 ≤ d * (d + 1) := by
    have hd₁ : 1 ≤ d := hd
    have hd₂ : 2 ≤ d + 1 := by omega
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ d * (d + 1) := Nat.mul_le_mul hd₁ hd₂
  have hApos : 0 < Module.finrank ℝ A.direction := by
    rw [parameters_finrank_direction Q V htrans]
    exact Nat.div_pos htwo (by norm_num)
  have hnebot : A.direction ≠ ⊥ := by
    intro hbot
    have hz : Module.finrank ℝ A.direction = 0 := by rw [hbot]; simp
    omega
  obtain ⟨v, hv⟩ :=
    Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hnebot)
  obtain ⟨M, hM⟩ := parameters_nonempty Q V htrans
  let M' : Matrix I I ℝ := (v : Matrix I I ℝ) +ᵥ M
  have hM' : M' ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction v.property hM
  have hne : M ≠ M' := by
    intro heq
    apply hv
    apply Subtype.ext
    change (v : Matrix I I ℝ) = 0
    apply add_right_cancel (b := M)
    simpa [M', vadd_eq_add] using heq.symm
  have hnorm :
      normalization Q M.toEuclideanLin ≠
        normalization Q M'.toEuclideanLin := by
    intro heq
    apply hne
    apply Matrix.toEuclideanLin.injective
    exact normalization_injective Q heq
  have admissible (N : Matrix I I ℝ) (hN : N ∈ A) :
      IsCompl Q.graph (normalization Q N.toEuclideanLin) ∧
        IsLagrangian omega (normalization Q N.toEuclideanLin) ∧
        V ≤ normalization Q N.toEuclideanLin := by
    obtain ⟨hs, hle⟩ := (mem_parameters Q hQ V hV htrans N).mp hN
    exact ⟨normalization_isCompl Q N.toEuclideanLin,
      (normalization_isLagrangian_iff Q N.toEuclideanLin hQ).mpr
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mpr hs)), hle⟩
  exact ⟨normalization Q M.toEuclideanLin,
    normalization Q M'.toEuclideanLin,
    (admissible M hM).1, (admissible M hM).2.1, (admissible M hM).2.2,
    (admissible M' hM').1, (admissible M' hM').2.1,
    (admissible M' hM').2.2, hnorm⟩

end SteklovLean.ConformalNormalizationNonuniqueness

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalNormalizationNonuniqueness.normalization_not_unique_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalizationNonuniqueness.normalization_not_unique_of_finrank_lt
