module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import SteklovLean.Basic
public import SteklovLean.IntervalSteklov

@[expose] public section

/-!
# The Steklov operator as an unbounded operator, and its spectrum

This file formalises the spectral endgame of

  I. Kozyrev, *Discreteness of the Steklov Spectrum for Exterior Non-Compact
  Free-Boundary Minimal Surfaces with Regular Ends of Finite Total Curvature*,
  Theorem 6.2 (the Main Theorem),

on Mathlib's `LinearPMap`, i.e. with an **actual unbounded operator** carrying an
**actual domain**, rather than only with its resolvent.

## What is assumed and what is proved

Everything below is a theorem *about the structure* `SteklovOperator`.  The fields
of that structure are the paper's analytic theorems, entered as hypotheses; they
are not proved here, and this file makes no claim to prove them.  Concretely, of
the six steps of the proof of Theorem 6.2 (`paper1_publication.tex`, proof of
`thm:main_body`):

* **Step 1** (well-posedness of the augmented Dirichlet problem, giving a bounded
  normalised extension `H^{3/2} → W^{2,2}_δ`) — NOT formalised in any form.  It is
  absorbed, together with Step 4, into the resolvent fields `R`, `R_mem`,
  `R_right`, `R_left`.
* **Step 2** (the `L²`-realisation with `Dom(S) = H¹(∂Σ)`, obtained as the closure
  of the operator first defined on `H^{3/2}`) — the *statement* is available in
  Mathlib's vocabulary, as `LinearPMap.HasCore`; see the section
  `StepsTwoAndThree`.  It is neither assumed nor proved here: the structure simply
  starts from the `L²`-realisation `S`.
* **Step 3** (symmetry) — a field, `symm`.  Note that Mathlib has no `IsSymmetric`
  predicate for a `LinearPMap`; symmetry is spelled `S.IsFormalAdjoint S`, and
  that unfolds to `⟪S x, y⟫ = ⟪x, S y⟫` for `x, y` in the domain.
* **Step 4** (compact resolvent: `S + lam` bijective with bounded inverse, then
  Rellich) — the *conclusion* is a group of fields (`R`, `R_compact`, `R_mem`,
  `R_right`, `R_left`); the Fredholm/index-zero argument that produces it is not
  formalised.  In the intended model `R_compact` is the only place where
  compactness of `∂Σ` enters.
* **Step 5** (self-adjointness) — **PROVED**, `SteklovOperator.isSelfAdjoint`.
  This is the file's headline; see below.
* **Step 6** (Riesz–Schauder for the compact resolvent, then the passage back to
  `S`) — **PROVED**, in the following sense: the eigenvalue correspondence
  `σ ↔ (σ + lam)⁻¹` (`isEigenvalue_iff`, `mem_spectrum_iff`), finite multiplicity
  (`finiteDimensional_eigenspace`), discreteness (`finite_isEigenvalue`) and
  `σ_n → +∞` (`tendsto_atTop`) are all theorems.  The *lower bound* that Step 6
  needs in order to upgrade `|σ_n| → ∞` to `σ_n → +∞` is the paper's Gårding
  estimate (Corollary 5.21); it is not proved here either, and enters as the
  explicit hypothesis `FormBddBelow C` on the two theorems that use it.

So: one of the six steps is proved outright, one more is proved from the previous
ones, and the analytic content of the remaining four is hypothesis.  None of it is
an `axiom`; every `#print axioms` at the foot of this file is pinned to Lean's
three core axioms by `#guard_msgs`, so a regression fails the build.

## The headline: Step 5

`SteklovOperator.isSelfAdjoint` proves the criterion behind Step 5:

> a densely defined symmetric operator which has a bounded, everywhere defined,
> two-sided inverse at a **real** point `-lam` of its resolvent set is
> self-adjoint.

This criterion is **not in Mathlib**, and neither is any substitute for it (see
the survey below).  The proof given here is the classical one: the resolvent
recovers every vector of `Dom(S†)` from its `S†`-image, which forces
`Dom(S†) ⊆ Dom(S)`, and the reverse inclusion `S ≤ S†` is symmetry.  It is
self-contained (about 50 lines) and uses nothing about the Steklov setting; the
work needed to move it into Mathlib is to redo the inner-product manipulations
over an `RCLike` field, where the shift must stay real.

## Exactly what Mathlib has, and does not have, for unbounded operators

The older file `SteklovLean.Basic` got this wrong in one direction and this
paragraph corrects it.  Across the eight Mathlib files that mention `LinearPMap`,
what exists is:

* `LinearPMap` itself, with `domain`, the order `≤`, `ker`, `graph`;
* the adjoint `LinearPMap.adjoint` (notation `T†`), `IsFormalAdjoint`,
  `IsFormalAdjoint.le_adjoint`, `adjoint_isFormalAdjoint`, `adjoint_isClosed`;
* self-adjointness *as a definition*: `IsSelfAdjoint A ↔ A† = A`
  (`LinearPMap.isSelfAdjoint_def`), with the two consequences
  `IsSelfAdjoint.isClosed` and `IsSelfAdjoint.dense_domain`;
* closability: `IsClosable`, `closure`, `HasCore`, `closureHasCore`;
* the inverse `LinearPMap.inverse`, with `inverse_domain`, `inverse_graph`,
  `inverse_apply_eq`.

What does **not** exist, anywhere in Mathlib, is: a spectrum or a resolvent set
for a `LinearPMap`; any *criterion* for self-adjointness (basic criterion,
Kato–Rellich, ...); essential self-adjointness; a functional calculus or a
spectral theorem for unbounded self-adjoint operators — Mathlib's continuous
functional calculus is for C\*-algebras and never touches `LinearPMap`.

Symmetry is **not** on that list.  The notion is present, under the name
`IsFormalAdjoint` (`Analysis/InnerProductSpace/LinearPMap.lean:74`), and so is the
easy half `T ≤ T†` (`IsFormalAdjoint.le_adjoint`, `:195`), which `isSelfAdjoint`
below uses.  What is absent is only the *spelling* `IsSymmetric` for a partial map
(`LinearMap.IsSymmetric` is stated only for total maps `E →ₗ[𝕜] E`), and — the
part with content — the reverse inclusion `T† ≤ T` from invertibility at a real
point, which is exactly what this file proves.

That is why the spectral statements below are routed through the **bounded**
resolvent `R`, to which Mathlib's compact-operator theory does apply, and why
`isSelfAdjoint` had to be proved by hand.

## Relation to `SteklovLean.Basic`

`SteklovLean.Basic` is not superseded and is imported, not replaced.  The two
structures do different things:

* `SteklovSetup` abstracts *properties of the resolvent*: it carries a bounded map
  `sol : H → V`, a compact embedding `emb : V → H`, and the symmetry of the
  composite.  It has no operator, no domain, and nothing ties `sol` to a Steklov
  problem — an audit found that `SteklovSetup` is satisfied by a structure whose
  entire "Steklov spectrum" is `{-1}`.  Its `steklovEigenvalue` is therefore a
  *definition* phrased via the resolvent, and its discreteness theorem must
  *assume* the resolvent injective.
* `SteklovOperator` models *the operator itself*.  `IsEigenvalue` is now a
  statement about `S`, injectivity of `R` is a *theorem* (`R_injective`), and the
  correspondence with the resolvent's spectrum is a *theorem*
  (`isEigenvalue_iff`).  This is the faithful model.

What is reused from `Basic` verbatim is its abstract machinery, in particular
`finite_hasEigenvalue_of_le` — the genuinely missing Mathlib lemma that a compact
symmetric operator has only finitely many eigenvalues outside a disc about the
origin — which drives `finite_isEigenvalue` here.  The symplectic section of
`Basic` (`IsIsotropic.exists_isLagrangian_isCompl_finrank`,
`not_isLagrangian_of_two_ends`), which belongs to Sections 5 and 8 of the paper,
is untouched by this file.

## Main results

* `SteklovOperator.isSelfAdjoint` — Step 5.  The Mathlib-worthy one.
* `SteklovOperator.isClosed` — hence `S` is closed.
* `SteklovOperator.R_injective`, `R_isSymmetric`, `R_isSelfAdjoint` — the
  resolvent is injective and self-adjoint; in `Basic` injectivity had to be
  assumed.
* `SteklovOperator.mem_eigenspace_iff`, `eigenspace_eq_resolvent_eigenspace`,
  `isEigenvalue_iff`, `mem_spectrum_iff` — Step 6's correspondence, at the level
  of vectors, of eigenvalues, and of the full spectrum of `R`.
* `SteklovOperator.finiteDimensional_eigenspace` — finite multiplicity, stated on
  the eigenspace **of `S`**.
* `SteklovOperator.finite_isEigenvalue` — discreteness: finitely many Steklov
  eigenvalues in any bounded interval, with no injectivity hypothesis.
* `SteklovOperator.tendsto_atTop` — `σ_n → +∞`, **conditional on** the Gårding
  lower bound `FormBddBelow C`, which is a hypothesis and not a theorem here.
  `Basic` has no counterpart at all.
* `SteklovOperator.inverse_eq` — the design is compatible with Mathlib's own
  `LinearPMap.inverse`: the partial-map inverse of `S + lam` is the graph of the
  bounded `R`.
* `intervalOperator` — the worked example of `SteklovLean.IntervalSteklov`,
  re-expressed as a genuine unbounded-operator setup, and
  `intervalOperator_isEigenvalue_iff`: the Steklov spectrum of `[0,1]` is `{0, 2}`,
  now as a statement about the operator `S` rather than about a definition phrased
  via the resolvent.  Both witnesses in this file are finite-dimensional, so they
  establish non-vacuity but do not exercise compactness non-trivially.
-/

open scoped LinearPMap

noncomputable section

namespace SteklovLean.PMapSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ## 1. The operator -/

/-- **The Steklov operator of Theorem 6.2, as an unbounded operator.**

`H` is `L²(∂Σ)`.  `S` is the `L²`-realisation of the Steklov operator of Step 2,
with `Dom(S) = H¹(∂Σ)`; `lam` is the real shift of Step 4; `R` is the resolvent
`(S + lam)⁻¹ : L² → L²`, bounded and compact.

Every field is a hypothesis: these are the paper's analytic theorems, and none of
them is proved in this package.  In the intended model `R_compact` is
Rellich–Kondrachov on the compact boundary `∂Σ`, and it is the only field where
compactness of `∂Σ` is used; `R_mem` is elliptic regularity; `R_right`/`R_left`
are the bijectivity of `S + lam` supplied by Steps 1 and 4.

Contrast with `SteklovSetup` of `SteklovLean.Basic`, which carries no operator and
no domain, and whose solution map is tied to nothing. -/
structure SteklovOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- The `L²`-realisation of the Steklov operator, an unbounded operator with
  domain `H¹(∂Σ)` (Step 2 of the paper's proof). -/
  S : H →ₗ.[ℝ] H
  /-- `H¹(∂Σ)` is dense in `L²(∂Σ)`. -/
  dense_domain : Dense (S.domain : Set H)
  /-- Symmetry, Proposition 6.1 of the paper (Step 3), in the `L²`-realisation.
  Mathlib has no `IsSymmetric` for partial maps, so this is spelled as `S` being a
  formal adjoint of itself. -/
  symm : S.IsFormalAdjoint S
  /-- The real shift of Step 4, for which `S + lam` is invertible. -/
  lam : ℝ
  /-- The resolvent `(S + lam)⁻¹`, bounded and defined on all of `L²(∂Σ)`.  That it
  is bounded is the content of Steps 1 and 4 and is not proved here. -/
  R : H →L[ℝ] H
  /-- Rellich–Kondrachov on the compact boundary: `R` factors through `H¹ ↪ L²`,
  hence is compact.  In the intended model this is the only field that uses
  compactness of `∂Σ`. -/
  R_compact : IsCompactOperator (R : H → H)
  /-- Elliptic regularity: the resolvent lands in the domain of `S`. -/
  R_mem : ∀ x : H, R x ∈ S.domain
  /-- `R` is a right inverse of `S + lam`. -/
  R_right : ∀ x : H, S ⟨R x, R_mem x⟩ + lam • R x = x
  /-- `R` is a left inverse of `S + lam`. -/
  R_left : ∀ x : S.domain, R (S x + lam • (x : H)) = (x : H)

namespace SteklovOperator

variable (D : SteklovOperator H)

/-- `σ` is a **Steklov eigenvalue**: a statement about `S` itself, not about the
resolvent. -/
def IsEigenvalue (σ : ℝ) : Prop := ∃ x : D.S.domain, (x : H) ≠ 0 ∧ D.S x = σ • (x : H)

/-- The `σ`-eigenspace of `S`, as a submodule of `L²(∂Σ)`. -/
def eigenspace (σ : ℝ) : Submodule ℝ H where
  carrier := {x : H | ∃ hx : x ∈ D.S.domain, D.S ⟨x, hx⟩ = σ • x}
  zero_mem' := ⟨Submodule.zero_mem _, by
    have hz : (⟨(0 : H), Submodule.zero_mem _⟩ : D.S.domain) = 0 := rfl
    rw [hz, LinearPMap.map_zero, smul_zero]⟩
  add_mem' := by
    rintro x y ⟨hx, hSx⟩ ⟨hy, hSy⟩
    refine ⟨Submodule.add_mem _ hx hy, ?_⟩
    have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : D.S.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, LinearPMap.map_add, hSx, hSy, smul_add]
  smul_mem' := by
    rintro c x ⟨hx, hSx⟩
    refine ⟨Submodule.smul_mem _ c hx, ?_⟩
    have hsmul : (⟨c • x, Submodule.smul_mem _ c hx⟩ : D.S.domain) = c • (⟨x, hx⟩ : D.S.domain) :=
      rfl
    rw [hsmul, LinearPMap.map_smul, hSx, smul_comm]

@[simp] theorem mem_eigenspace {σ : ℝ} {x : H} :
    x ∈ D.eigenspace σ ↔ ∃ hx : x ∈ D.S.domain, D.S ⟨x, hx⟩ = σ • x := Iff.rfl

/-- **The Gårding lower bound, as a hypothesis.**  `FormBddBelow C` says that the
quadratic form of `S` is bounded below by `-C` on the domain.  This is Corollary
5.21 of the paper; it is *not* proved in this package, and every theorem that uses
it carries it explicitly. -/
def FormBddBelow (C : ℝ) : Prop := ∀ x : D.S.domain, -C * ‖(x : H)‖ ^ 2 ≤ inner ℝ (D.S x) (x : H)

variable {D}

/-! ## 2. Elementary consequences for the resolvent -/

/-- The resolvent is injective.  In `SteklovLean.Basic` this had to be assumed
(`SteklovSetup.finite_eigenvalues_of_le` takes `hinj` as a hypothesis); here it
follows from `R_right`. -/
theorem R_injective : Function.Injective (D.R : H → H) := by
  intro a b hab
  have ha := D.R_right a
  have hb := D.R_right b
  rw [← ha, ← hb]
  congr 1
  · congr 1
    exact Subtype.ext hab
  · rw [hab]

/-- The resolvent is symmetric, by symmetry of `S`. -/
theorem R_isSymmetric : (D.R : H →ₗ[ℝ] H).IsSymmetric := by
  intro a b
  have h : inner ℝ (D.S ⟨D.R a, D.R_mem a⟩) (D.R b)
      = inner ℝ (D.R a) (D.S ⟨D.R b, D.R_mem b⟩) :=
    D.symm ⟨D.R a, D.R_mem a⟩ ⟨D.R b, D.R_mem b⟩
  have ha := D.R_right a
  have hb := D.R_right b
  show inner ℝ (D.R a) b = inner ℝ a (D.R b)
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [h]

/-- The resolvent is self-adjoint as a bounded operator.  (For a bounded
everywhere-defined operator on a complete space, symmetric and self-adjoint
coincide — Mathlib's `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`.  The
corresponding statement for the *unbounded* `S` is the next section, and there it
is not automatic.) -/
theorem R_isSelfAdjoint : IsSelfAdjoint D.R :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 R_isSymmetric

/-! ## 3. Step 5: self-adjointness of the unbounded operator -/

/-- **Step 5 of the paper's proof of Theorem 6.2: `S` is self-adjoint.**

The criterion proved here is: *a densely defined symmetric operator possessing a
bounded, everywhere defined, two-sided inverse at a real point `-lam` is
self-adjoint.*  Mathlib has `LinearPMap.adjoint` and the *definition*
`IsSelfAdjoint A ↔ A† = A`, but no criterion of any kind for verifying it, so this
is proved from scratch.

The proof: symmetry and density give `S ≤ S†` (Mathlib).  For the converse, the
key step `hkey` shows that the resolvent recovers each `y ∈ Dom(S†)` from
`S† y + lam • y`; hence `Dom(S†) ⊆ Dom(S)`, and on that common domain the two
operators agree. -/
theorem isSelfAdjoint : IsSelfAdjoint D.S := by
  have hd := D.dense_domain
  have hle : D.S ≤ D.S† := LinearPMap.IsFormalAdjoint.le_adjoint hd D.symm
  -- Every `y` in the domain of the adjoint is recovered by the resolvent.
  have hkey : ∀ (y : H) (hy : y ∈ (D.S†).domain),
      D.R (D.S† ⟨y, hy⟩ + D.lam • y) = y := by
    intro y hy
    set z : H := D.S† ⟨y, hy⟩ with hz
    set w : H := D.R (z + D.lam • y) with hw
    have hwmem : w ∈ D.S.domain := D.R_mem _
    have hws : D.S ⟨w, hwmem⟩ + D.lam • w = z + D.lam • y := D.R_right _
    have hfa : ∀ x : D.S.domain, inner ℝ z (x : H) = inner ℝ y (D.S x) := fun x =>
      LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
    have horth : ∀ x : D.S.domain, inner ℝ (w - y) (D.S x + D.lam • (x : H)) = (0 : ℝ) := by
      intro x
      have h1 : inner ℝ w (D.S x + D.lam • (x : H))
          = inner ℝ (D.S ⟨w, hwmem⟩ + D.lam • w) (x : H) := by
        rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          D.symm ⟨w, hwmem⟩ x]
      have h2 : inner ℝ y (D.S x + D.lam • (x : H))
          = inner ℝ (z + D.lam • y) (x : H) := by
        rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hfa x]
      rw [inner_sub_left, h1, h2, hws, sub_self]
    have hzero : inner ℝ (w - y) (w - y) = (0 : ℝ) := by
      have hx := horth ⟨D.R (w - y), D.R_mem (w - y)⟩
      rwa [D.R_right (w - y)] at hx
    have hwy : w - y = 0 := inner_self_eq_zero.mp hzero
    rw [hw] at hwy
    exact sub_eq_zero.mp hwy
  -- hence the adjoint's domain is contained in the domain of `S`
  have hdom : (D.S†).domain ≤ D.S.domain := by
    intro y hy
    rw [← hkey y hy]
    exact D.R_mem _
  -- and on it the two operators agree
  have hge : D.S† ≤ D.S := by
    refine ⟨hdom, ?_⟩
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    have hy'' : y' = y := hyy.symm
    subst hy''
    have hsubeq : (⟨D.R (D.S† ⟨y', hy⟩ + D.lam • y'), D.R_mem _⟩ : D.S.domain)
        = ⟨y', hy'⟩ := Subtype.ext (hkey y' hy)
    have hR := D.R_right (D.S† ⟨y', hy⟩ + D.lam • y')
    rw [hsubeq, hkey y' hy] at hR
    exact (add_right_cancel hR).symm
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm hge hle

/-- `S` is a closed operator.  Immediate from `isSelfAdjoint` and Mathlib's
`IsSelfAdjoint.isClosed`. -/
theorem isClosed : D.S.IsClosed := IsSelfAdjoint.isClosed isSelfAdjoint

/-! ## 4. Step 6, first half: the correspondence with the resolvent -/

/-- The eigenspaces correspond, **elementwise**: `x` is a `(σ + lam)⁻¹`-eigenvector
of the resolvent exactly when it lies in the domain of `S` and is a
`σ`-eigenvector of `S`.  This is where the domain bookkeeping of `LinearPMap`
actually has to be done. -/
theorem mem_eigenspace_iff {σ : ℝ} (h : σ + D.lam ≠ 0) (x : H) :
    x ∈ Module.End.eigenspace (D.R : Module.End ℝ H) (σ + D.lam)⁻¹ ↔
      ∃ hx : x ∈ D.S.domain, D.S ⟨x, hx⟩ = σ • x := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hRx
    set mu : ℝ := (σ + D.lam)⁻¹ with hmu
    have hmu0 : mu ≠ 0 := inv_ne_zero h
    have hms : mu * (σ + D.lam) = 1 := by rw [hmu]; exact inv_mul_cancel₀ h
    have hRx' : D.R x = mu • x := hRx
    have hxdom : x ∈ D.S.domain := by
      have hh : mu⁻¹ • D.R x ∈ D.S.domain := Submodule.smul_mem _ _ (D.R_mem x)
      rwa [hRx', smul_smul, inv_mul_cancel₀ hmu0, one_smul] at hh
    refine ⟨hxdom, ?_⟩
    have hsub : (⟨D.R x, D.R_mem x⟩ : D.S.domain) = mu • (⟨x, hxdom⟩ : D.S.domain) :=
      Subtype.ext (by simpa using hRx')
    have hkey := D.R_right x
    rw [hsub, LinearPMap.map_smul, hRx'] at hkey
    set y : H := D.S (⟨x, hxdom⟩ : D.S.domain) with hy
    have hkey' : mu • y + (D.lam * mu) • x = x := by rw [← smul_smul]; exact hkey
    have h2 : mu • y = x - (D.lam * mu) • x := eq_sub_of_add_eq hkey'
    have hfin : mu • y = mu • (σ • x) := by
      have hcoef : mu * σ = 1 - D.lam * mu := by nlinarith [hms]
      rw [smul_smul, hcoef, sub_smul, one_smul]
      exact h2
    show y = σ • x
    exact smul_right_injective H hmu0 hfin
  · rintro ⟨hx, hSx⟩
    have hR : D.R (D.S ⟨x, hx⟩ + D.lam • x) = x := D.R_left ⟨x, hx⟩
    rw [hSx, ← add_smul] at hR
    have hRsm : (σ + D.lam) • D.R x = x := by
      conv_rhs => rw [← hR]
      rw [ContinuousLinearMap.map_smul]
    show D.R x = (σ + D.lam)⁻¹ • x
    conv_rhs => rw [← hRsm]
    rw [smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The `σ`-eigenspace of `S` *is* the `(σ + lam)⁻¹`-eigenspace of the resolvent,
as submodules. -/
theorem eigenspace_eq_resolvent_eigenspace {σ : ℝ} (h : σ + D.lam ≠ 0) :
    D.eigenspace σ = Module.End.eigenspace (D.R : Module.End ℝ H) (σ + D.lam)⁻¹ :=
  Submodule.ext fun x => (mem_eigenspace_iff h x).symm

/-- Being an eigenvalue means having a nonzero eigenspace. -/
theorem isEigenvalue_iff_eigenspace_ne_bot {σ : ℝ} :
    D.IsEigenvalue σ ↔ D.eigenspace σ ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    exact ⟨(x : H), ⟨x.2, hx⟩, hx0⟩
  · rintro ⟨x, ⟨hxd, hxS⟩, hx0⟩
    exact ⟨⟨x, hxd⟩, hx0, hxS⟩

/-- An eigenvalue never hits the shift, so the correspondence `σ ↦ (σ + lam)⁻¹` is
total on eigenvalues.  No hypothesis beyond the structure. -/
theorem add_lam_ne_zero {σ : ℝ} (h : D.IsEigenvalue σ) : σ + D.lam ≠ 0 := by
  obtain ⟨x, hx0, hx⟩ := h
  intro h0
  have hR := D.R_left x
  rw [hx, ← add_smul, h0, zero_smul, map_zero] at hR
  exact hx0 hR.symm

/-- **Step 6's correspondence at the level of eigenvalues.** -/
theorem isEigenvalue_iff {σ : ℝ} (h : σ + D.lam ≠ 0) :
    D.IsEigenvalue σ ↔ Module.End.HasEigenvalue (D.R : Module.End ℝ H) (σ + D.lam)⁻¹ := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    exact ⟨(x : H), (mem_eigenspace_iff h _).2 ⟨x.2, hx⟩, hx0⟩
  · rintro ⟨x, hxmem, hx0⟩
    obtain ⟨hxdom, hxS⟩ := (mem_eigenspace_iff h x).1 hxmem
    exact ⟨⟨x, hxdom⟩, hx0, hxS⟩

/-- The forward half of `isEigenvalue_iff` needs no hypothesis: `add_lam_ne_zero`
supplies it. -/
theorem hasEigenvalue_resolvent {σ : ℝ} (h : D.IsEigenvalue σ) :
    Module.End.HasEigenvalue (D.R : Module.End ℝ H) (σ + D.lam)⁻¹ :=
  (isEigenvalue_iff (add_lam_ne_zero h)).1 h

/-- **Finite multiplicity** of every Steklov eigenvalue, stated on the eigenspace
of `S` itself. -/
theorem finiteDimensional_eigenspace {σ : ℝ} (h : σ + D.lam ≠ 0) :
    FiniteDimensional ℝ (D.eigenspace σ) := by
  rw [eigenspace_eq_resolvent_eigenspace h]
  exact ContinuousLinearMap.finite_dimensional_eigenspace D.R_compact _ (inv_ne_zero h)

/-- The **whole** spectrum of the resolvent away from `0`, not merely its point
spectrum, is accounted for by Steklov eigenvalues.  (Nothing is claimed about
`0 ∈ spectrum ℝ R`, which is the normal state of affairs for a compact operator in
infinite dimensions.) -/
theorem mem_spectrum_iff {mu : ℝ} (hmu : mu ≠ 0) :
    mu ∈ spectrum ℝ D.R ↔ ∃ σ : ℝ, D.IsEigenvalue σ ∧ mu = (σ + D.lam)⁻¹ := by
  rw [← IsCompactOperator.hasEigenvalue_iff_mem_spectrum D.R_compact hmu]
  constructor
  · intro hev
    refine ⟨mu⁻¹ - D.lam, ?_, ?_⟩
    · have hne : (mu⁻¹ - D.lam) + D.lam ≠ 0 := by
        simpa using inv_ne_zero hmu
      refine (isEigenvalue_iff hne).2 ?_
      simpa using hev
    · rw [sub_add_cancel, inv_inv]
  · rintro ⟨σ, hσ, rfl⟩
    exact hasEigenvalue_resolvent hσ

/-! ## 5. Step 6, second half: discreteness, and `σ_n → +∞` -/

/-- **Discreteness (Theorem 6.2).**  Only finitely many Steklov eigenvalues lie in
any bounded interval.  Unlike `SteklovSetup.finite_eigenvalues_of_le`, this needs
no injectivity hypothesis: the role it played there is taken here by
`add_lam_ne_zero`, and injectivity of `R` is in any case a theorem
(`R_injective`).

The engine is `finite_hasEigenvalue_of_le` from `SteklovLean.Basic`, reused
unchanged. -/
theorem finite_isEigenvalue (M : ℝ) : {σ : ℝ | D.IsEigenvalue σ ∧ |σ| ≤ M}.Finite := by
  set C : ℝ := |M| + |D.lam| + 1 with hC
  have hCpos : 0 < C := by
    have h1 := abs_nonneg M
    have h2 := abs_nonneg D.lam
    rw [hC]; linarith
  have hε : 0 < C⁻¹ := inv_pos.mpr hCpos
  refine Set.Finite.of_finite_image (f := fun σ : ℝ => (σ + D.lam)⁻¹)
    (Set.Finite.subset (finite_hasEigenvalue_of_le D.R_compact D.R_isSymmetric hε) ?_) ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    have hne : σ + D.lam ≠ 0 := add_lam_ne_zero hσ.1
    refine ⟨hasEigenvalue_resolvent hσ.1, ?_⟩
    have hle : |σ + D.lam| ≤ C := by
      have h1 : |σ + D.lam| ≤ |σ| + |D.lam| := abs_add_le _ _
      have h2 : |σ| ≤ |M| := le_trans hσ.2 (le_abs_self M)
      rw [hC]; linarith
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.mpr hne) hle
  · intro a _ha b _hb hab
    have := inv_injective hab
    linarith

/-- Under the Gårding hypothesis `FormBddBelow C`, every Steklov eigenvalue is
`≥ -C`.  The hypothesis is the paper's Corollary 5.21 and is not proved here. -/
theorem le_of_isEigenvalue {C : ℝ} (hC : D.FormBddBelow C) {σ : ℝ} (h : D.IsEigenvalue σ) :
    -C ≤ σ := by
  obtain ⟨x, hx0, hx⟩ := h
  have hn : (0 : ℝ) < ‖(x : H)‖ ^ 2 := by positivity
  have hform := hC x
  rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hform
  nlinarith

/-- **`σ_n → +∞`**, in the form that does not require choosing an enumeration: any
injective sequence of Steklov eigenvalues tends to `+∞`.

CONDITIONAL: on the Gårding lower bound `FormBddBelow C`, which is a hypothesis of
this theorem and is not proved anywhere in this package.  `SteklovLean.Basic` has
no counterpart to this statement at all. -/
theorem tendsto_atTop {C : ℝ} (hC : D.FormBddBelow C) (σ : ℕ → ℝ)
    (hinj : Function.Injective σ) (heig : ∀ n, D.IsEigenvalue (σ n)) :
    Filter.Tendsto σ Filter.atTop Filter.atTop := by
  rw [← Nat.cofinite_eq_atTop, Filter.tendsto_atTop]
  intro M
  rw [Filter.eventually_cofinite]
  have hsub : {n : ℕ | ¬ M ≤ σ n} ⊆
      σ ⁻¹' {s : ℝ | D.IsEigenvalue s ∧ |s| ≤ max |M| C} := by
    intro n hn
    simp only [Set.mem_ofPred_eq, not_le] at hn
    refine ⟨heig n, abs_le.2 ⟨?_, ?_⟩⟩
    · have h1 : -C ≤ σ n := le_of_isEigenvalue hC (heig n)
      have h2 : C ≤ max |M| C := le_max_right _ _
      linarith
    · have h1 : M ≤ |M| := le_abs_self M
      have h2 : |M| ≤ max |M| C := le_max_left _ _
      linarith
  exact Set.Finite.subset
    (Set.Finite.preimage hinj.injOn (finite_isEigenvalue (max |M| C))) hsub

/-! ## 6. Compatibility with Mathlib's `LinearPMap.inverse` -/

/-- `(S + lam) x = S x + lam • x`, with `S + lam` formed as Mathlib's `+ᵥ` action
of a total linear map on a partial one (same domain as `S`). -/
theorem vadd_apply (x : D.S.domain) :
    ((D.lam • LinearMap.id : H →ₗ[ℝ] H) +ᵥ D.S) x = D.S x + D.lam • (x : H) := by
  rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, add_comm]

/-- The design agrees with Mathlib's own partial-map inverse: `LinearPMap.inverse`
of `S + lam` is the graph of the bounded resolvent `R`, viewed as a partial map
with domain everything.

Carrying `R` as a `ContinuousLinearMap` in the structure is nonetheless
deliberate, and this theorem does not make it redundant: `LinearPMap.inverse`
yields no boundedness whatsoever, and boundedness of the inverse is exactly what
Step 4 of the paper proves. -/
theorem inverse_eq :
    ((D.lam • LinearMap.id : H →ₗ[ℝ] H) +ᵥ D.S).inverse = (D.R : H →ₗ[ℝ] H).toPMap ⊤ := by
  have hker : ((D.lam • LinearMap.id : H →ₗ[ℝ] H) +ᵥ D.S).ker = ⊥ := by
    rw [LinearPMap.ker_eq_bot']
    intro x hx
    rw [vadd_apply x] at hx
    have hRx := D.R_left x
    rw [hx, map_zero] at hRx
    exact Subtype.ext hRx.symm
  have hsurj : ∀ y : H,
      ((D.lam • LinearMap.id : H →ₗ[ℝ] H) +ᵥ D.S) ⟨D.R y, D.R_mem y⟩ = y := fun y => by
    rw [vadd_apply]; exact D.R_right y
  have hdom : ((D.lam • LinearMap.id : H →ₗ[ℝ] H) +ᵥ D.S).inverse.domain = ⊤ := by
    rw [LinearPMap.inverse_domain, eq_top_iff]
    rintro y -
    exact ⟨⟨D.R y, D.R_mem y⟩, hsurj y⟩
  refine LinearPMap.ext (by rw [hdom, LinearMap.toPMap_domain]) ?_
  intro y hy _hy'
  rw [LinearPMap.inverse_apply_eq hker (y := ⟨y, hy⟩) (hsurj y)]
  rfl

end SteklovOperator

/-! ## 7. Steps 2 and 3 in Mathlib's vocabulary

Neither step is proved here, and neither is a field of `SteklovOperator` in the
form the paper states it.  What the following `example`s record is that both are
*statable* with what Mathlib already has, so that a later refinement of the
structure has a target to aim at.

Step 3 (symmetry) is `LinearPMap.IsFormalAdjoint` of `S` with itself — and it
unfolds definitionally to the paper's `⟪S f, g⟫ = ⟪f, S g⟫`.

Step 2 says that `S` is the closure of the operator first defined on
`H^{3/2}(∂Σ)`.  That is exactly `LinearPMap.HasCore`. -/

section StepsTwoAndThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

example (S : H →ₗ.[ℝ] H) :
    S.IsFormalAdjoint S ↔ ∀ x y : S.domain, inner ℝ (S x) (y : H) = inner ℝ (x : H) (S y) :=
  Iff.rfl

example (D : SteklovOperator H) (P : Submodule ℝ H) (h : D.S.HasCore P) :
    (D.S.domRestrict P).closure = D.S := h.closure_eq

example (D : SteklovOperator H) (P : Submodule ℝ H) (h : D.S.HasCore P) :
    P ≤ D.S.domain := h.le_domain

end StepsTwoAndThree

/-! ## 8. Non-vacuity

Both witnesses below are finite-dimensional.  They show that the hypotheses of
`SteklovOperator` are satisfiable — so that nothing above is vacuously true — but
they do not exercise compactness of the resolvent in any non-trivial way. -/

section NonVacuity

/-- The degenerate witness: the identity on `ℝ`, with `lam = 0`. -/
def trivialOperator : SteklovOperator ℝ where
  S := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤
  dense_domain := by simp
  symm := fun _ _ => rfl
  lam := 0
  R := ContinuousLinearMap.id ℝ ℝ
  R_compact := isCompactOperator_of_locallyCompactSpace_dom _
  R_mem := fun _ => Submodule.mem_top
  R_right := fun x => by
    show (x : ℝ) + (0 : ℝ) • x = x
    rw [zero_smul, add_zero]
  R_left := fun x => by
    show (x : ℝ) + (0 : ℝ) • (x : ℝ) = (x : ℝ)
    rw [zero_smul, add_zero]

theorem steklovOperator_nonempty : Nonempty (SteklovOperator ℝ) := ⟨trivialOperator⟩

open SteklovLean.Interval

/-- Symmetry of the Dirichlet-to-Neumann map of the unit interval.
`SteklovLean.IntervalSteklov` proved symmetry only for the resolvent, because
`SteklovSetup` never needed more. -/
theorem dtn_isSymmetric (v w : E2) :
    inner ℝ (dtnLin v) w = inner ℝ v (dtnLin w) := by
  rw [inner2, inner2]
  show (v 0 - v 1) * w 0 + (v 1 - v 0) * w 1 = v 0 * (w 0 - w 1) + v 1 * (w 1 - w 0)
  ring

/-- The Steklov problem of the unit interval, as a genuine unbounded-operator
setup.  Its two inverse fields are literally the two identities
`dtn_add_one_res` and `res_dtn_add_one` already proved in
`SteklovLean.IntervalSteklov`, with `lam = 1`. -/
def intervalOperator : SteklovOperator E2 where
  S := (dtnLin : E2 →ₗ[ℝ] E2).toPMap ⊤
  dense_domain := by simp
  symm := fun v w => dtn_isSymmetric _ _
  lam := 1
  R := res
  R_compact := isCompactOperator_of_locallyCompactSpace_dom _
  R_mem := fun _ => Submodule.mem_top
  R_right := fun v => by rw [one_smul]; exact dtn_add_one_res v
  R_left := fun v => by rw [one_smul]; exact res_dtn_add_one v

/-- **The Steklov spectrum of the unit interval is `{0, 2}`** — the classical
answer, now as a statement about the operator `S` itself rather than about a
definition phrased via the resolvent. -/
theorem intervalOperator_isEigenvalue_iff (σ : ℝ) :
    intervalOperator.IsEigenvalue σ ↔ σ = 0 ∨ σ = 2 := by
  by_cases h : σ + (1 : ℝ) = 0
  · constructor
    · intro hσ
      exact absurd h (SteklovOperator.add_lam_ne_zero hσ)
    · rintro (rfl | rfl) <;> norm_num at h
  · rw [SteklovOperator.isEigenvalue_iff (D := intervalOperator) h]
    show Module.End.HasEigenvalue (res : Module.End ℝ E2) (σ + 1)⁻¹ ↔ _
    rw [res_hasEigenvalue_iff]
    constructor
    · rintro (h1 | h1)
      · left
        have h2 : σ + 1 = 1 := by
          field_simp at h1
          linarith
        linarith
      · right
        have h2 : σ + 1 = 3 := by
          rw [inv_eq_iff_eq_inv] at h1
          rw [h1]; norm_num
        linarith
    · rintro (rfl | rfl)
      · left; norm_num
      · right; norm_num

end NonVacuity

end SteklovLean.PMapSpectral

section AxiomCheck
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.R_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.R_injective
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.R_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.R_isSymmetric
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.R_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.R_isSelfAdjoint
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.isClosed
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.mem_eigenspace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.mem_eigenspace_iff
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.eigenspace_eq_resolvent_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.eigenspace_eq_resolvent_eigenspace
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.isEigenvalue_iff_eigenspace_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.isEigenvalue_iff_eigenspace_ne_bot
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.add_lam_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.add_lam_ne_zero
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.isEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.isEigenvalue_iff
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.hasEigenvalue_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.hasEigenvalue_resolvent
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.finiteDimensional_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.finiteDimensional_eigenspace
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.mem_spectrum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.mem_spectrum_iff
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.finite_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.finite_isEigenvalue
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.le_of_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.le_of_isEigenvalue
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.tendsto_atTop
/-- info: 'SteklovLean.PMapSpectral.SteklovOperator.inverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.SteklovOperator.inverse_eq
/-- info: 'SteklovLean.PMapSpectral.steklovOperator_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.steklovOperator_nonempty
/-- info: 'SteklovLean.PMapSpectral.intervalOperator_isEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectral.intervalOperator_isEigenvalue_iff
end AxiomCheck
