module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Peetre
public import SteklovLean.Schauder
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Maps.Strict.Module

@[expose] public section

/-!
# Atkinson: a parametrix modulo compacts is a Fredholm certificate

Elliptic theory — and Lockhart–McOwen with it — never proves Fredholmness by inspecting kernel and
cokernel.  It builds a **parametrix**: an operator inverting the given one *modulo compacts*, made
out of an interior parametrix and model inverses on the ends, glued by cutoffs.  The passage from
that to Fredholmness is Atkinson's theorem, and it is what this file provides.

Mathlib has a Fredholm API (`ContinuousLinearMap.IsFredholm`) but it knows nothing about compact
operators: its quasi-inverses are inverses modulo *finite rank*.  So the bridge below is not
available upstream.

## Main results

* `apriori_of_leftParametrix` — a left parametrix modulo a compact operator IS an a priori
  estimate, so `SteklovLean.Peetre` applies verbatim.
* `finiteDimensional_ker_of_leftParametrix`, `isClosed_range_of_leftParametrix` — hence
  semi-Fredholmness.
* `finiteDimensional_ker_one_add` — the special case `T = 1 + K`, Riesz' theorem in the form
  Mathlib lacks.
* `fredholm_of_parametrix` — in a Hilbert space a two-sided parametrix gives the classical
  Fredholm trio: finite-dimensional kernel, closed range, finite-dimensional cokernel.  The
  cokernel half needs the adjoint of a compact operator to be compact — Schauder's theorem, absent
  from Mathlib and therefore proved in `SteklovLean.Schauder`.
* `isFredholm_of_parametrix` — the same, in Mathlib's own `ContinuousLinearMap.IsFredholm`.
-/

open SteklovLean.Peetre

noncomputable section

namespace SteklovLean.Atkinson

section Banach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `S` is a **left parametrix** for `T` with remainder `K`: an inverse modulo `K`. -/
def IsLeftParametrix (S : Y →L[ℝ] X) (T : X →L[ℝ] Y) (K : X →L[ℝ] X) : Prop :=
  ∀ x, S (T x) = x + K x

/-- `S` is a **right parametrix** for `T` with remainder `K`. -/
def IsRightParametrix (S : Y →L[ℝ] X) (T : X →L[ℝ] Y) (K : Y →L[ℝ] Y) : Prop :=
  ∀ y, T (S y) = y + K y

omit [CompleteSpace X] in
/-- **A parametrix is an a priori estimate.**  This is the whole bridge: the elliptic side of the
argument produces a parametrix, and Peetre's lemma consumes an estimate. -/
theorem apriori_of_leftParametrix {T : X →L[ℝ] Y} {S : Y →L[ℝ] X} {K : X →L[ℝ] X}
    (h : IsLeftParametrix S T K) : APriori T K (max ‖S‖ 1) := by
  intro x
  have hx : x = S (T x) - K x := by
    rw [h x]
    abel
  have h1 : ‖S (T x)‖ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm (T x)
  have h2 : ‖x‖ ≤ ‖S (T x)‖ + ‖K x‖ := by
    conv_lhs => rw [hx]
    exact norm_sub_le _ _
  nlinarith [le_max_left ‖S‖ 1, le_max_right (‖S‖) 1, norm_nonneg (T x), norm_nonneg (K x),
    norm_nonneg (S (T x))]

/-- **Semi-Fredholm from a parametrix, first half.** -/
theorem finiteDimensional_ker_of_leftParametrix {T : X →L[ℝ] Y} {S : Y →L[ℝ] X} {K : X →L[ℝ] X}
    (hK : IsCompactOperator K) (h : IsLeftParametrix S T K) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) :=
  finiteDimensional_ker hK (apriori_of_leftParametrix h)

/-- **Semi-Fredholm from a parametrix, second half.** -/
theorem isClosed_range_of_leftParametrix {T : X →L[ℝ] Y} {S : Y →L[ℝ] X} {K : X →L[ℝ] X}
    (hK : IsCompactOperator K) (h : IsLeftParametrix S T K) :
    IsClosed (Set.range (T : X → Y)) :=
  isClosed_range hK (apriori_of_leftParametrix h)

/-- **Riesz' theorem in the form Mathlib lacks**: `1 + K` has finite-dimensional kernel and closed
range for compact `K`.  Here the parametrix is the identity. -/
theorem finiteDimensional_ker_one_add (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    FiniteDimensional ℝ
      (LinearMap.ker ((ContinuousLinearMap.id ℝ X + K : X →L[ℝ] X) : X →ₗ[ℝ] X)) := by
  refine finiteDimensional_ker_of_leftParametrix (S := ContinuousLinearMap.id ℝ X) hK ?_
  intro x
  simp

theorem isClosed_range_one_add (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    IsClosed (Set.range ((ContinuousLinearMap.id ℝ X + K : X →L[ℝ] X) : X → X)) := by
  refine isClosed_range_of_leftParametrix (S := ContinuousLinearMap.id ℝ X) hK ?_
  intro x
  simp

end Banach

/-! ## The cokernel, in a Hilbert space -/

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- taking adjoints turns a right parametrix into a left parametrix for the adjoint -/
theorem isLeftParametrix_adjoint {T : E →L[ℝ] F} {S : F →L[ℝ] E} {K : F →L[ℝ] F}
    (h : IsRightParametrix S T K) :
    IsLeftParametrix (ContinuousLinearMap.adjoint S) (ContinuousLinearMap.adjoint T)
      (ContinuousLinearMap.adjoint K) := by
  intro y
  have hcomp : (T ∘L S) = ContinuousLinearMap.id ℝ F + K := by
    ext z
    simpa using h z
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp
  rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_id] at hadj
  exact congrArg (fun A : F →L[ℝ] F ↦ A y) hadj

/-- **The cokernel is finite-dimensional.**  Adjoining the right parametrix and applying Peetre to
the adjoint; the compactness of `K†` is Schauder's theorem, proved in `SteklovLean.Schauder`. -/
theorem finiteDimensional_orthogonal_range {T : E →L[ℝ] F} {S : F →L[ℝ] E} {K : F →L[ℝ] F}
    (hK : IsCompactOperator (K : F → F)) (h : IsRightParametrix S T K) :
    FiniteDimensional ℝ ((LinearMap.range (T : E →ₗ[ℝ] F))ᗮ) := by
  have hKadj : IsCompactOperator ((ContinuousLinearMap.adjoint K : F →L[ℝ] F) : F → F) :=
    SteklovLean.Schauder.isCompactOperator_adjoint hK
  have hker := finiteDimensional_ker_of_leftParametrix hKadj (isLeftParametrix_adjoint h)
  have hortho : (LinearMap.range (T : E →ₗ[ℝ] F))ᗮ
      = LinearMap.ker ((ContinuousLinearMap.adjoint T : F →L[ℝ] E) : F →ₗ[ℝ] E) :=
    ContinuousLinearMap.orthogonal_range T
  rw [hortho]
  exact hker

/-- **Atkinson's theorem, in the Hilbert setting.**  A two-sided parametrix modulo compacts gives
the classical Fredholm trio.  This is the abstract statement that elliptic theory — and
Lockhart–McOwen on a manifold with cylindrical ends — actually invokes. -/
theorem fredholm_of_parametrix {T : E →L[ℝ] F} {S : F →L[ℝ] E} {K : E →L[ℝ] E} {K' : F →L[ℝ] F}
    (hK : IsCompactOperator (K : E → E)) (hK' : IsCompactOperator (K' : F → F))
    (hleft : IsLeftParametrix S T K) (hright : IsRightParametrix S T K') :
    FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) ∧
      IsClosed (Set.range (T : E → F)) ∧
      FiniteDimensional ℝ ((LinearMap.range (T : E →ₗ[ℝ] F))ᗮ) :=
  ⟨finiteDimensional_ker_of_leftParametrix hK hleft,
    isClosed_range_of_leftParametrix hK hleft,
    finiteDimensional_orthogonal_range hK' hright⟩

end Hilbert

/-! ## Bridging to Mathlib's `IsFredholm`

Mathlib's `ContinuousLinearMap.IsFredholm` asks for five things.  Three are the classical trio
above; the other two — strictness and closed-complementedness of the kernel — are automatic here,
by the open mapping theorem and by finite dimensionality. -/

section Bridge

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **A closed-range operator between Banach spaces is strict.**  This is the open mapping theorem
applied to the corestriction, whose target is complete because the range is closed. -/
theorem isStrictMap_of_isClosed_range {T : E →L[ℝ] F} (h : IsClosed (Set.range (T : E → F))) :
    Topology.IsStrictMap (T : E → F) := by
  have hcl : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    rwa [LinearMap.coe_range]
  have hcomplete : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] F)) := hcl.completeSpace_coe
  set T' : E →L[ℝ] (LinearMap.range (T : E →ₗ[ℝ] F)) :=
    T.codRestrict (LinearMap.range (T : E →ₗ[ℝ] F)) (fun x ↦ LinearMap.mem_range_self _ x) with hT'
  have hsurj : Function.Surjective (T' : E → LinearMap.range (T : E →ₗ[ℝ] F)) := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hopen : IsOpenMap (T' : E → LinearMap.range (T : E →ₗ[ℝ] F)) := T'.isOpenMap hsurj
  have key : Topology.IsStrictMap ((T : E →ₗ[ℝ] F) : E → F) := by
    rw [LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict]
    exact ⟨hsurj, T'.continuous, hopen⟩
  exact key

omit [CompleteSpace E] in
/-- **A finite-dimensional orthogonal complement makes the range co-finitely generated.** -/
theorem coFG_range_of_finiteDimensional_orthogonal {T : E →L[ℝ] F}
    (h : IsClosed (Set.range (T : E → F)))
    (hfin : FiniteDimensional ℝ ((LinearMap.range (T : E →ₗ[ℝ] F))ᗮ)) :
    (LinearMap.range (T : E →ₗ[ℝ] F)).CoFG := by
  have hcl : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    rwa [LinearMap.coe_range]
  have hcomplete : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] F)) := hcl.completeSpace_coe
  have hcompl : IsCompl (LinearMap.range (T : E →ₗ[ℝ] F))
      (LinearMap.range (T : E →ₗ[ℝ] F))ᗮ := Submodule.isCompl_orthogonal _
  have e := Submodule.quotientEquivOfIsCompl _ _ hcompl
  exact Module.Finite.equiv e.symm

/-- **Atkinson, packaged in Mathlib's `IsFredholm`.**  A two-sided parametrix modulo compacts
makes `T` a Fredholm operator in the sense of `ContinuousLinearMap.IsFredholm`. -/
theorem isFredholm_of_parametrix {T : E →L[ℝ] F} {S : F →L[ℝ] E} {K : E →L[ℝ] E} {K' : F →L[ℝ] F}
    (hK : IsCompactOperator (K : E → E)) (hK' : IsCompactOperator (K' : F → F))
    (hleft : IsLeftParametrix S T K) (hright : IsRightParametrix S T K') :
    T.IsFredholm := by
  obtain ⟨hker, hrange, hcoker⟩ := fredholm_of_parametrix hK hK' hleft hright
  have hcl : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    rwa [LinearMap.coe_range]
  refine ⟨isStrictMap_of_isClosed_range hrange, hcl, hker,
    coFG_range_of_finiteDimensional_orthogonal hrange hcoker, ?_⟩
  have : FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) := hker
  exact Submodule.ClosedComplemented.of_finiteDimensional _

/-- A surjective bounded operator with finite-dimensional kernel is Fredholm.

For the geometric Dirichlet operator, surjectivity is supplied by the global
Dirichlet solve and finite-dimensionality of the kernel by the Peetre estimate;
no additional cokernel argument is needed. -/
theorem isFredholm_of_surjective_of_finiteDimensional_ker {T : E →L[ℝ] F}
    (hsurj : Function.Surjective (T : E → F))
    (hker : FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) :
    T.IsFredholm := by
  have hrangeSet : Set.range (T : E → F) = Set.univ := Set.range_eq_univ.mpr hsurj
  have hclosed : IsClosed (Set.range (T : E → F)) := hrangeSet ▸ isClosed_univ
  have hcl : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    rwa [LinearMap.coe_range]
  have hrange : LinearMap.range (T : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have horth : (LinearMap.range (T : E →ₗ[ℝ] F))ᗮ = ⊥ := by
    rw [hrange, Submodule.top_orthogonal_eq_bot]
  have hfinOrth : FiniteDimensional ℝ ((LinearMap.range (T : E →ₗ[ℝ] F))ᗮ) := by
    rw [horth]
    infer_instance
  refine ⟨isStrictMap_of_isClosed_range hclosed, hcl, hker,
    coFG_range_of_finiteDimensional_orthogonal hclosed hfinOrth, ?_⟩
  let _ : FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) := hker
  exact Submodule.ClosedComplemented.of_finiteDimensional _

/-- A surjective operator satisfying a Peetre estimate modulo a compact map is
Fredholm.  This is the direct abstract bridge used by the geometric Dirichlet
construction. -/
theorem isFredholm_of_peetre_of_surjective
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : E →L[ℝ] F} {K : E →L[ℝ] Z} {C : ℝ}
    (hK : IsCompactOperator K) (hest : Peetre.APriori T K C)
    (hsurj : Function.Surjective (T : E → F)) : T.IsFredholm :=
  isFredholm_of_surjective_of_finiteDimensional_ker hsurj
    (Peetre.finiteDimensional_ker hK hest)

end Bridge

end SteklovLean.Atkinson

section AxiomCheck
/-- info: 'SteklovLean.Atkinson.apriori_of_leftParametrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.apriori_of_leftParametrix
/-- info: 'SteklovLean.Atkinson.finiteDimensional_ker_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.finiteDimensional_ker_one_add
/-- info: 'SteklovLean.Atkinson.isLeftParametrix_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.isLeftParametrix_adjoint
/-- info: 'SteklovLean.Atkinson.isFredholm_of_surjective_of_finiteDimensional_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.isFredholm_of_surjective_of_finiteDimensional_ker
/-- info: 'SteklovLean.Atkinson.isFredholm_of_peetre_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.isFredholm_of_peetre_of_surjective
/-- info: 'SteklovLean.Atkinson.fredholm_of_parametrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.fredholm_of_parametrix
/-- info: 'SteklovLean.Atkinson.isStrictMap_of_isClosed_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.isStrictMap_of_isClosed_range
/-- info: 'SteklovLean.Atkinson.isFredholm_of_parametrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Atkinson.isFredholm_of_parametrix
end AxiomCheck
