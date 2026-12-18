module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-!
# Schauder's theorem: the adjoint of a compact operator is compact

`SteklovLean.Atkinson` needed this to get the cokernel of an operator with a parametrix, and
carried it as a hypothesis because Mathlib does not have it.  Here it is proved, in the Hilbert
setting, which is the one the application lives in.

The proof is the short Hilbert-space one.  For `v` in the source of the adjoint,

  `‖T† v‖² = ⟪v, T (T† v)⟫ ≤ ‖v‖ · ‖T (T† v)‖`,

so the adjoint's values on the unit ball are controlled by those of the compact operator `T ∘ T†`:
a finite net for the latter pulls back to a finite net for the former, which is total boundedness,
which is compactness after taking closures.
-/

open Metric Set
open scoped InnerProductSpace

noncomputable section

namespace SteklovLean.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The key estimate.**  The adjoint is controlled, quadratically, by `T ∘ T†`. -/
theorem norm_adjoint_sq_le (T : E →L[ℝ] F) (v : F) :
    ‖(ContinuousLinearMap.adjoint T) v‖ ^ 2
      ≤ ‖v‖ * ‖T ((ContinuousLinearMap.adjoint T) v)‖ := by
  set S := ContinuousLinearMap.adjoint T with hS
  have h1 : ‖S v‖ ^ 2 = ⟪S v, S v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
  have h2 : (⟪S v, S v⟫_ℝ) = ⟪v, T (S v)⟫_ℝ := by
    rw [hS, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2]
  calc (⟪v, T (S v)⟫_ℝ) ≤ |⟪v, T (S v)⟫_ℝ| := le_abs_self _
    _ ≤ ‖v‖ * ‖T (S v)‖ := abs_real_inner_le_norm _ _

/-- **Schauder's theorem** in a Hilbert space: the adjoint of a compact operator is compact. -/
theorem isCompactOperator_adjoint {T : E →L[ℝ] F} (hT : IsCompactOperator (T : E → F)) :
    IsCompactOperator ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F → E) := by
  classical
  set S : F →L[ℝ] E := ContinuousLinearMap.adjoint T with hSdef
  -- `T ∘ T†` is compact, being a compact operator followed by a bounded one
  have hTS : IsCompactOperator ((T.comp S : F →L[ℝ] F) : F → F) := by
    have h := hT.comp_clm S
    exact h
  suffices h : IsCompactOperator ((S : F →ₗ[ℝ] E) : F → E) by exact h
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (S : F →ₗ[ℝ] E) one_pos]
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- a finite net for the image of the ball under `T ∘ T†`
  have htb : TotallyBounded ((T.comp S : F → F) '' closedBall (0:F) 1) :=
    TotallyBounded.subset subset_closure
      (hTS.isCompact_closure_image_closedBall 1).totallyBounded
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, htfin, hcover⟩ := htb (ε ^ 2 / 4) (by positivity)
  -- pull it back: for each net point that is hit, choose a preimage in the ball
  set A : F → Set F :=
    fun n ↦ {y | y ∈ closedBall (0:F) 1 ∧ (T.comp S) y ∈ ball n (ε ^ 2 / 4)} with hA
  set pick : F → F := fun n ↦ if h : (A n).Nonempty then h.choose else 0 with hpick
  refine ⟨(fun n ↦ S (pick n)) '' t, htfin.image _, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨n, hnt, hn⟩ := Set.mem_iUnion₂.1 (hcover ⟨y, hy, rfl⟩)
  have hAne : (A n).Nonempty := ⟨y, hy, hn⟩
  have hpickmem : pick n ∈ A n := by
    rw [hpick]
    simp only [hAne, dite_eq_left]
    exact hAne.choose_spec
  refine Set.mem_iUnion₂.2 ⟨S (pick n), ⟨n, hnt, rfl⟩, ?_⟩
  -- the two points are close because their `T ∘ T†` images are
  have hballs : ‖(T.comp S) y - (T.comp S) (pick n)‖ < 2 * (ε ^ 2 / 4) := by
    have h1 : ‖(T.comp S) y - n‖ < ε ^ 2 / 4 := by
      rw [← dist_eq_norm]
      exact hn
    have h2 : ‖n - (T.comp S) (pick n)‖ < ε ^ 2 / 4 := by
      rw [← dist_eq_norm, dist_comm]
      exact hpickmem.2
    calc ‖(T.comp S) y - (T.comp S) (pick n)‖
        = ‖((T.comp S) y - n) + (n - (T.comp S) (pick n))‖ := by
          congr 1
          abel
      _ ≤ ‖(T.comp S) y - n‖ + ‖n - (T.comp S) (pick n)‖ := norm_add_le _ _
      _ < 2 * (ε ^ 2 / 4) := by linarith
  have hnorms : ‖y - pick n‖ ≤ 2 := by
    have h1 : ‖y‖ ≤ 1 := by
      have := hy
      rw [mem_closedBall, dist_zero_right] at this
      exact this
    have h2 : ‖pick n‖ ≤ 1 := by
      have := hpickmem.1
      rw [mem_closedBall, dist_zero_right] at this
      exact this
    calc ‖y - pick n‖ ≤ ‖y‖ + ‖pick n‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hkey := norm_adjoint_sq_le T (y - pick n)
  have hsub : (ContinuousLinearMap.adjoint T) (y - pick n) = S y - S (pick n) := by
    rw [← hSdef, map_sub]
  have hTsub : T (S y - S (pick n)) = (T.comp S) y - (T.comp S) (pick n) := by
    rw [map_sub]
    rfl
  rw [hsub, hTsub] at hkey
  -- and hence so are their adjoint images
  have hfinal : ‖S y - S (pick n)‖ ^ 2 < ε ^ 2 := by
    calc ‖S y - S (pick n)‖ ^ 2
        ≤ ‖y - pick n‖ * ‖(T.comp S) y - (T.comp S) (pick n)‖ := hkey
      _ ≤ 2 * ‖(T.comp S) y - (T.comp S) (pick n)‖ := by
          refine mul_le_mul_of_nonneg_right hnorms (norm_nonneg _)
      _ < 2 * (2 * (ε ^ 2 / 4)) := by
          exact mul_lt_mul_of_pos_left hballs (by norm_num)
      _ = ε ^ 2 := by ring
  rw [mem_ball, dist_eq_norm]
  exact (abs_lt_of_sq_lt_sq' hfinal (le_of_lt hε)).2

end SteklovLean.Schauder

section AxiomCheck
/-- info: 'SteklovLean.Schauder.norm_adjoint_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Schauder.norm_adjoint_sq_le
/-- info: 'SteklovLean.Schauder.isCompactOperator_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Schauder.isCompactOperator_adjoint
end AxiomCheck
