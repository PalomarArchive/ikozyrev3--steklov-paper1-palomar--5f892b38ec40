module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Atkinson
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
# The index of a Fredholm operator

Mathlib's `ContinuousLinearMap.IsFredholm` (2026) has no index: the number `dim ker - dim coker`,
which is the whole point of Fredholm theory and the object Lockhart–McOwen's index-change formula
computes, does not exist upstream.  This file defines it and proves what can be proved without the
composition formula.

## Main results

* `index` — `dim ker - dim coker`, as an integer.
* `index_eq_zero_of_bijective` — an isomorphism has index zero.
* `index_eq_finrank_sub` — in finite dimensions the index is `dim E - dim F`: the index IS
  rank–nullity, and in particular it does not depend on the operator at all.
* `surjective_of_isFredholm_of_adjoint_injective` — a real Hilbert-space Fredholm operator is
  onto when its adjoint has trivial kernel.
* `index_adjoint` — in a Hilbert space, with both ranges closed, `index T† = - index T`.  The
  proof is the orthogonal decomposition: the cokernel of `T` is the kernel of `T†`.
* `index_eq_zero_of_isSelfAdjoint` — hence a self-adjoint Fredholm operator has index zero.  This
  is the reason the Steklov operator of the paper has a balanced kernel and cokernel.
-/

open Module

noncomputable section

namespace SteklovLean.Index

section Def

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The index of an operator**: `dim ker - dim coker`.  For a Fredholm operator both are finite
and this is the classical index; for others Mathlib's `finrank` convention makes it a harmless
integer. -/
def index (T : E →L[𝕜] F) : ℤ :=
  (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ)
    - (finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) : ℤ)

theorem index_def (T : E →L[𝕜] F) :
    index T = (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ)
      - (finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) : ℤ) := rfl

/-- **An isomorphism has index zero.** -/
theorem index_eq_zero_of_bijective {T : E →L[𝕜] F} (h : Function.Bijective (T : E → F)) :
    index T = 0 := by
  have hker : LinearMap.ker (T : E →ₗ[𝕜] F) = ⊥ := LinearMap.ker_eq_bot.2 h.1
  have hrange : LinearMap.range (T : E →ₗ[𝕜] F) = ⊤ := LinearMap.range_eq_top.2 h.2
  have hsub : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := by
    constructor
    intro a b
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        refine (Submodule.Quotient.eq _).2 ?_
        rw [hrange]
        exact Submodule.mem_top
  rw [index_def, hker, finrank_bot, finrank_zero_of_subsingleton]
  simp

/-- **For a surjective operator the index is the dimension of its kernel.**

This is purely algebraic: surjectivity makes the cokernel trivial.  In
particular, once a geometric Dirichlet operator is known to be onto, its
remaining index computation is exactly the lower-dimensional kernel count. -/
theorem index_eq_finrank_ker_of_surjective {T : E →L[𝕜] F}
    (hT : Function.Surjective (T : E → F)) :
    index T = (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ) := by
  have hrange : LinearMap.range (T : E →ₗ[𝕜] F) = ⊤ := LinearMap.range_eq_top.2 hT
  have hsub : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := by
    constructor
    intro a b
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        refine (Submodule.Quotient.eq _).2 ?_
        rw [hrange]
        exact Submodule.mem_top
  have hcoker : finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 0 :=
    Module.finrank_zero_iff.mpr hsub
  rw [index_def, hcoker]
  simp

/-- An injective Fredholm operator of index zero is surjective.

This is the exact algebraic/Fredholm reduction used for the shifted operator in
Paper 1.  It does **not** establish either Fredholmness or the index computation
for any particular geometric operator. -/
theorem surjective_of_injective_of_isFredholm_of_index_eq_zero {T : E →L[𝕜] F}
    (hinj : Function.Injective (T : E → F)) (hfred : T.IsFredholm) (hindex : index T = 0) :
    Function.Surjective (T : E → F) := by
  let _ : Module.Finite 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := hfred.finite_coker
  have hker : LinearMap.ker (T : E →ₗ[𝕜] F) = ⊥ := LinearMap.ker_eq_bot.2 hinj
  have hcoker : finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 0 := by
    rw [index_def, hker, finrank_bot] at hindex
    omega
  have hsub : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) :=
    Module.finrank_zero_iff.mp hcoker
  intro y
  have hy : (Submodule.Quotient.mk y : F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (T : E →ₗ[𝕜] F))).mp hy

@[simp] theorem index_id : index (ContinuousLinearMap.id 𝕜 E) = 0 :=
  index_eq_zero_of_bijective Function.bijective_id

/-- **In finite dimensions the index is rank–nullity**: it equals `dim E - dim F`, and so does not
depend on the operator. -/
theorem index_eq_finrank_sub [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] (T : E →L[𝕜] F) :
    index T = (finrank 𝕜 E : ℤ) - (finrank 𝕜 F : ℤ) := by
  have h1 : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) + finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F))
      = finrank 𝕜 E := LinearMap.finrank_range_add_finrank_ker _
  have h2 : finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F))
      + finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) = finrank 𝕜 F :=
    Submodule.finrank_quotient_add_finrank _
  rw [index_def]
  omega

end Def

/-! ## The adjoint reverses the index -/

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The cokernel of `T` is the kernel of `T†`**, in the only sense that matters here: they have
the same dimension.  This is the orthogonal decomposition of a closed range. -/
theorem finrank_quotient_range_eq (T : E →L[ℝ] F) (h : IsClosed (Set.range (T : E → F))) :
    finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))
      = finrank ℝ (LinearMap.ker ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F →ₗ[ℝ] E)) := by
  have hcl : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    rwa [LinearMap.coe_range]
  have hcomplete : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] F)) := hcl.completeSpace_coe
  have hcompl : IsCompl (LinearMap.range (T : E →ₗ[ℝ] F))
      (LinearMap.range (T : E →ₗ[ℝ] F))ᗮ := Submodule.isCompl_orthogonal _
  have e := Submodule.quotientEquivOfIsCompl _ _ hcompl
  rw [e.finrank_eq]
  exact (LinearEquiv.ofEq _ _ (ContinuousLinearMap.orthogonal_range T)).finrank_eq

/-- A Fredholm operator between real Hilbert spaces is surjective when its adjoint is injective.

Fredholmness supplies a closed range and a finite-dimensional cokernel.  Orthogonal
decomposition identifies the dimension of that cokernel with the dimension of the adjoint
kernel.  Injectivity of the adjoint therefore makes the quotient by the range subsingleton,
which is exactly surjectivity. -/
theorem surjective_of_isFredholm_of_adjoint_injective {T : E →L[ℝ] F}
    (hfred : T.IsFredholm)
    (hadj : Function.Injective
      (ContinuousLinearMap.adjoint T : F → E)) :
    Function.Surjective (T : E → F) := by
  let _ : Module.Finite ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hfred.finite_coker
  have hclosed : IsClosed (Set.range (T : E → F)) := by
    have hrange : Set.range (T : E → F) =
        ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
      ext y
      constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, hx⟩
    rw [hrange]
    exact hfred.isClosed_range
  have hdim := finrank_quotient_range_eq T hclosed
  have hker : LinearMap.ker
      ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F →ₗ[ℝ] E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hadj
  have hcoker : finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) = 0 := by
    rw [hdim, hker, finrank_bot]
  have hsub : Subsingleton (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) :=
    Module.finrank_zero_iff.mp hcoker
  intro y
  have hy : (Submodule.Quotient.mk y : F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (T : E →ₗ[ℝ] F))).mp hy

/-- **The adjoint reverses the index.** -/
theorem index_adjoint (T : E →L[ℝ] F) (h : IsClosed (Set.range (T : E → F)))
    (h' : IsClosed (Set.range ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F → E))) :
    index (ContinuousLinearMap.adjoint T) = - index T := by
  have h1 : finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))
      = finrank ℝ (LinearMap.ker ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F →ₗ[ℝ] E)) :=
    finrank_quotient_range_eq T h
  have h2 : finrank ℝ (E ⧸ LinearMap.range ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) :
        F →ₗ[ℝ] E))
      = finrank ℝ (LinearMap.ker ((ContinuousLinearMap.adjoint
          (ContinuousLinearMap.adjoint T) : E →L[ℝ] F) : E →ₗ[ℝ] F)) :=
    finrank_quotient_range_eq (ContinuousLinearMap.adjoint T) h'
  rw [ContinuousLinearMap.adjoint_adjoint] at h2
  rw [index_def, index_def, h1, h2]
  ring

/-- **A self-adjoint Fredholm operator has index zero.**  In the paper this is why the Steklov
operator's kernel and cokernel balance. -/
theorem index_eq_zero_of_isSelfAdjoint {T : E →L[ℝ] E}
    (hT : ContinuousLinearMap.adjoint T = T) (h : IsClosed (Set.range (T : E → E))) :
    index T = 0 := by
  have := index_adjoint T h (by rwa [hT])
  rw [hT] at this
  linarith

end Hilbert

end SteklovLean.Index

section AxiomCheck
/-- info: 'SteklovLean.Index.index_eq_zero_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.index_eq_zero_of_bijective
/-- info: 'SteklovLean.Index.index_eq_finrank_ker_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.index_eq_finrank_ker_of_surjective
/-- info: 'SteklovLean.Index.surjective_of_injective_of_isFredholm_of_index_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.surjective_of_injective_of_isFredholm_of_index_eq_zero
/-- info: 'SteklovLean.Index.index_eq_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.index_eq_finrank_sub
/-- info: 'SteklovLean.Index.surjective_of_isFredholm_of_adjoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.surjective_of_isFredholm_of_adjoint_injective
/-- info: 'SteklovLean.Index.index_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.index_adjoint
/-- info: 'SteklovLean.Index.index_eq_zero_of_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Index.index_eq_zero_of_isSelfAdjoint
end AxiomCheck
