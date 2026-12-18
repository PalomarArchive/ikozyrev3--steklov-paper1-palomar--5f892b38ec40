module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Basic
public import SteklovLean.Index
public import SteklovLean.PMapSpectral
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# The analytic input of Theorem 6.2, itemised

This file answers one question about

  I. Kozyrev, *Discreteness of the Steklov Spectrum for Exterior Non-Compact
  Free-Boundary Minimal Surfaces with Regular Ends of Finite Total Curvature*,
  Theorem 6.2 (`paper1_publication.tex:601`),

namely: *exactly which analytic facts does the proof consume, and what follows
from them by pure algebra?*  The answer is the structure `Paper1AnalyticInput`
below.  Its fields are the paper's analytic theorems, entered as hypotheses; the
theorems in the second half of the file are what the paper's Steps 1-6 deduce
from them.

## The honest count

**Theorem 6.2 is proved from 38 paper obligations, carried by 37 structure
projections (two obligations share one projection).  `PAPER1_ALIGNMENT.json` is the
authoritative ledger and `scripts/audit_paper1_alignment.py` enforces it; it currently
records `proved = 5`, `reduction = 28`, `model = 5`, `absent = 0`.  No complete
`Paper1AnalyticInput` is constructed anywhere in this package, so the headline stays
conditional regardless of that count.**

The obligations are carried by the 37 fields of `Paper1AnalyticInput` (15 of them
data — the maps and the constants — and 22 of them properties).  Five are realised on
concrete carriers, as their own `PACKAGE:` lines state; the rest are hypotheses, and
none is proved for the paper's own surface: they involve weighted Sobolev
spaces on a non-compact manifold, Lockhart-McOwen Fredholm theory, a
pseudodifferential calculus and sharp Gårding, none of which exists in Mathlib or
here.  Each field's docstring names the line of `paper1_publication.tex` it comes
from — field 26 is the one exception, and says why — and says, in the form
`PACKAGE: ...`, what if anything this package has towards it.  The three standard
answers are

* `PACKAGE: absent` — nothing here bears on it;
* `PACKAGE: reduction only, <file>` — a theorem here would produce this field
  from *other* unformalised statements (e.g. `apriori` is exactly the hypothesis
  that `SteklovLean.Peetre` consumes, and `SteklovLean.Basic.apriori_of_parametrix`
  would produce it from a parametrix that this package also does not build);
* `PACKAGE: model case only, <file>` — a finite-dimensional or one-dimensional
  worked example satisfies it, which shows non-vacuity and nothing more.

A handful of fields answer off that scale, where the scale does not fit: fields 32
and 34 are constants that come free with the field that uses them, and field 33
(`lam_gt`) reads "this is a choice, not a theorem".  The shift-only bridge below
removes that free choice by taking `λ = C₀ + 1`, but proves nothing about the
Gårding constant or the lower-bound estimate.  **Five fields are answered
`PACKAGE: proved` — 1 (`lap`), 4 (`j32`), 13 (`xco`), 14 (`fb`), 37 (`H_infinite`) —
on concrete carriers rather than on the paper's surface.**  What keeps the headline
conditional is not the count but the absence of any complete instance, and
it is the honest progress metric this file exists to publish: what is formalised
is the *deduction*, never the analysis.

## What the deduction gives

`Paper1AnalyticInput.main_theorem` is a conditional spectral skeleton for Theorem 6.2.  It is
stated for a 37-projection package, but its compiled proof projects only 30 fields; seven
fields (`om_symplectic`, `finrank_Adata`, `finrank_Kdir`, `q_inj_Kdir`, `q_xco_indep`,
`transverse`, and `dirichlet_surjective`) feed an auxiliary construction branch that
`main_theorem` bypasses.  That split is machine-checked by
`SteklovLean.Paper1DependencyAudit`, and the build fails if it changes.  An earlier revision
of this docstring said "29 of 38" and listed `bdry` and `green` among the bypassed fields;
the audit refutes both — each is projected, through `LV` and `LV_eq`.  Of the 30 projected
fields only 25 are load-bearing: the same six conclusions are derivable from 25, so Green's
identity and coordinate isotropy are dependencies of the assembled proof without being
necessary to it.  In particular, this declaration is not the paper's geometric
headline theorem.  Subject to those limitations, it proves six spectral conclusions —

1. the resolvent is compact (Step 4's factorisation, via `SteklovLean.Basic`);
2. the `L²`-realisation is **self-adjoint** (Step 5, via
   `SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint`);
3. the spectrum is bounded below by `-C₀` (Corollary 5.21, `paper:557`);
4. only finitely many eigenvalues in a bounded interval (Step 6, discreteness);
5. `-1` is an eigenvalue (Proposition 5.24, `paper:621`);
6. the eigenvalues are unbounded above.

Conclusion 2 is *not* proved here: it is imported.  The criterion "a densely
defined symmetric operator with a real point of the resolvent set is
self-adjoint" is proved, from scratch, in `SteklovLean.PMapSpectral`; this file
supplies the bridge `Paper1AnalyticInput.toSteklovOperator` that puts the
operator built from these 38 inputs into that file's `SteklovOperator` structure,
and `isEigen_iff` checks that the two files' notions of "Steklov eigenvalue"
agree, so that the imported Step 5 is a statement about *this* operator.

## Two tiers, and why

An earlier draft of this structure carried bijectivity of the augmented operator
`(Δ_g, Tr, L_V)` as a *field*.  It is not independent: the paper derives it
(Proposition 5.17, `paper:504-514`) from surjectivity of the unaugmented Dirichlet
operator `(Δ_g, Tr)` plus the symplectic bookkeeping, and that derivation is pure
linear algebra.  A field provable from other fields is a place where an
inconsistent instance can hide — one could satisfy it in a way incompatible with
the rest and never be caught — so it has been demoted:

* **tier 1**, the fields: only `dirichlet_surjective` is assumed;
* **tier 2**, theorems about the structure: `LVK_injective`, `LVK_bijective`,
  `aug_bij` (`aug` itself is now a *definition*, `lap.prod (tr.prod LV)`, not a
  field), and downstream of those `augEquiv`, `normExt`, `Sop`.

## Placeholder types

Seven type variables stand for spaces this package cannot yet define.  They are
deliberately left abstract rather than faked:

* `H` — `L²(∂Σ)`.  Mathlib has this one; it is abstract here only for uniformity.
* `V` — `H¹(∂Σ)`, the domain of the `L²`-realisation (`paper:607`).
* `B32` — `H^{3/2}(∂Σ)`, where the Steklov operator is first defined
  (`paper:522`).
* `B12` — `H^{1/2}(∂Σ)`, where the conormal derivative lands (`paper:522`).
* `W2` — `W^{2,2}_δ(Σ)`, the weighted Sobolev space of `paper:250-262` with
  `δ ∈ (-3,-2)`.  `SteklovLean.WeightedL2` and `SteklovLean.SobolevW12` build the
  `k = 0` and `k = 1` weighted spaces on a manifold but not `k = 2`, and not the
  space on `Σ` itself.
* `W0` — `W^{0,2}_{δ+2}(Σ) = L²_{δ+2}(Σ)`, the target of `Δ_g` (`paper:508`).
* `Adata` — `𝒜 ≅ ℝ⁶`, the space of asymptotic data (`paper:402-405`).  Finite
  dimensionality is an instance hypothesis; that the dimension is `6` is the field
  `finrank_Adata`, and it is `6` because there is exactly **one** end.  For `L`
  ends it would be `6L`, and nothing in this file is stated for `L ≥ 2`.

## Limitations

* Only the **one-ended** case is modelled (`finrank_Adata = 6`,
  `xco : Fin 3 → _`, `LV` valued in `ℝ³`).  The paper's multi-end Theorem 8.2 is
  not covered.
* `main_theorem`'s sixth conclusion is `∀ M, ∃ σ, IsEigen σ ∧ M < σ`.  That is
  strictly weaker than the paper's `σ_n → +∞`, which is a statement about an
  enumeration; the enumerated form lives in `SteklovLean.PMapSpectral` and is
  itself conditional on the Gårding bound.
* Nothing here says the operator is a pseudodifferential operator, and nothing
  here uses the geometry of `Σ`.  The structure is satisfied by anything with the
  listed algebra; it is a bookkeeping device for the deduction, not a model of a
  minimal surface.
* Field 5 records only the **algebraic** full-data map used by the later
  symplectic argument.  The paper additionally proves continuity of its three
  growing-coefficient extraction functionals (`paper:376-377`).  That assertion
  cannot even be stated with this interface: `Adata` has no topology and `q` is a
  `LinearMap`, not a `ContinuousLinearMap`.  Thus field 5 is a weakened conditional
  obligation, not the full analytic content of the cited lines.
-/

open Module (finrank)
open LinearMap (BilinForm)
open SteklovLean.Peetre

noncomputable section

namespace SteklovLean.Paper1Input

/-! ## 0. Symplectic linear algebra missing from `SteklovLean.Basic`

`SteklovLean.Basic` proves that a Lagrangian subspace has half the dimension
(`IsLagrangian.two_mul_finrank`); it does not prove the converse, which is what
turns the paper's `ω(x_i, x_j) = 0` into "`V` is Lagrangian".  These three lemmas
are general finite-dimensional symplectic linear algebra over an arbitrary field
and use nothing about the Steklov setting. -/

section SymplecticComplements

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  {ω : BilinForm K A} {W : Submodule K A}

/-- **Converse of `IsLagrangian.two_mul_finrank`**: an isotropic subspace of half
the dimension is Lagrangian. -/
theorem isLagrangian_of_isotropic_of_two_mul_finrank (hω : IsSymplectic ω)
    (hW : IsIsotropic ω W) (h : 2 * finrank K W = finrank K A) : IsLagrangian ω W := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg W
  have h2 : finrank K W ≤ finrank K A := Submodule.finrank_le W
  have h3 : finrank K (LinearMap.BilinForm.orthogonal ω W) ≤ finrank K W := by omega
  exact (Submodule.eq_of_le_of_finrank_le hW h3).symm

omit [FiniteDimensional K A] in
/-- Membership in the `ω`-orthogonal of a span, checked on generators. -/
theorem mem_orthogonal_span {ι : Type*} (ω : BilinForm K A) (v : ι → A) (m : A)
    (h : ∀ i, ω (v i) m = 0) :
    m ∈ LinearMap.BilinForm.orthogonal ω (Submodule.span K (Set.range v)) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  induction hn using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

omit [FiniteDimensional K A] in
/-- Isotropy of a span, from isotropy of the generators. -/
theorem isIsotropic_span {ι : Type*} (ω : BilinForm K A) (v : ι → A)
    (h : ∀ i j, ω (v i) (v j) = 0) : IsIsotropic ω (Submodule.span K (Set.range v)) := by
  rw [IsIsotropic, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  induction hn using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j i
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end SymplecticComplements

/-! ## 1a. Exact transfer contract for the weighted Laplacian

The paper's first analytic input is a bounded map from its weighted `W²` space to
its weighted `W⁰` space.  A future construction may first obtain the map on a
different, concretely defined completion (for example a supplied-connection
graph completion) and then identify both completions with the paper spaces.
The following definition records that transfer exactly.  It does **not** build
either identification or the model operator, so it is a reduction theorem and
does not close field (1) of `Paper1AnalyticInput`.
-/

section LaplaceTransfer

variable {W2 W0 X2 X0 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup X2] [NormedSpace ℝ X2]
  [NormedAddCommGroup X0] [NormedSpace ℝ X0]

/-- Transport a model continuous Laplace map through explicit identifications of
its domain and target.  The direction of `domainEquiv` is paper `W²` to the
model domain, while `targetEquiv` is paper `W⁰` to the model target. -/
def transportedLaplace (domainEquiv : W2 ≃L[ℝ] X2) (targetEquiv : W0 ≃L[ℝ] X0)
    (modelLaplace : X2 →L[ℝ] X0) : W2 →L[ℝ] W0 :=
  targetEquiv.symm.toContinuousLinearMap.comp
    (modelLaplace.comp domainEquiv.toContinuousLinearMap)

@[simp]
theorem transportedLaplace_apply (domainEquiv : W2 ≃L[ℝ] X2)
    (targetEquiv : W0 ≃L[ℝ] X0) (modelLaplace : X2 →L[ℝ] X0) (u : W2) :
    transportedLaplace domainEquiv targetEquiv modelLaplace u =
      targetEquiv.symm (modelLaplace (domainEquiv u)) := rfl

/-- The transferred operator has the expected product norm bound. -/
theorem norm_transportedLaplace_le (domainEquiv : W2 ≃L[ℝ] X2)
    (targetEquiv : W0 ≃L[ℝ] X0) (modelLaplace : X2 →L[ℝ] X0) :
    ‖transportedLaplace domainEquiv targetEquiv modelLaplace‖ ≤
      ‖targetEquiv.symm.toContinuousLinearMap‖ * ‖modelLaplace‖ *
        ‖domainEquiv.toContinuousLinearMap‖ := by
  calc
    ‖transportedLaplace domainEquiv targetEquiv modelLaplace‖ ≤
        ‖targetEquiv.symm.toContinuousLinearMap‖ *
          ‖modelLaplace.comp domainEquiv.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖targetEquiv.symm.toContinuousLinearMap‖ *
          (‖modelLaplace‖ * ‖domainEquiv.toContinuousLinearMap‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖targetEquiv.symm.toContinuousLinearMap‖ * ‖modelLaplace‖ *
          ‖domainEquiv.toContinuousLinearMap‖ := by
      simp [mul_assoc]

end LaplaceTransfer

/-! ## 1b. The canonical shift reduction -/

/-- The canonical real shift used by the Paper 1 resolvent argument. -/
def canonicalPaper1Shift (C0 : ℝ) : ℝ := C0 + 1

/-- The canonical shift is strictly larger than the supplied Gårding constant. -/
theorem canonicalPaper1Shift_gt (C0 : ℝ) : C0 < canonicalPaper1Shift C0 := by
  dsimp [canonicalPaper1Shift]
  linarith [(one_pos : (0 : ℝ) < 1)]

/-- The two shift fields of `Paper1AnalyticInput`, isolated from the other analytic inputs.
The constructor below supplies the shift and its strict bound from `C0`; it accepts neither
`lam` nor `lam_gt` as an input. -/
structure Paper1ShiftReductionInput (C0 : ℝ) where
  lam : ℝ
  lam_gt : C0 < lam

/-- Install the canonical shift `λ = C0 + 1` and derive its strict inequality. -/
def paper1_shift_input_of_C0 (C0 : ℝ) : Paper1ShiftReductionInput C0 where
  lam := canonicalPaper1Shift C0
  lam_gt := canonicalPaper1Shift_gt C0

/-- Directly consume the canonical shift bridge: both installed fields have the required values. -/
theorem paper1_shift_input_of_C0_consumer (C0 : ℝ) :
    let I := paper1_shift_input_of_C0 C0
    I.lam = C0 + 1 ∧ C0 < I.lam := by
  dsimp [paper1_shift_input_of_C0, canonicalPaper1Shift]
  exact ⟨rfl, by linarith [(one_pos : (0 : ℝ) < 1)]⟩

/-- Every real `C0` has a canonical shift package, so this reduction is nonvacuous. -/
theorem paper1_shift_input_of_C0_nonempty (C0 : ℝ) :
    Nonempty (Paper1ShiftReductionInput C0) :=
  ⟨paper1_shift_input_of_C0 C0⟩

/-! ## 1c. The canonical parametrix estimate constant -/

section ParametrixReduction

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A left-parametrix certificate for an operator and its lower-order embedding.  This deliberately
contains neither `Cest` nor `apriori`: both are derived from the factorisation identity below. -/
structure Paper1ParametrixReductionInput (H V : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  A : V →L[ℝ] H
  emb : V →L[ℝ] H
  S : H →L[ℝ] V
  R : H →L[ℝ] V
  hpar : ∀ x, S (A x) = x + R (emb x)

/-- The canonical estimate constant attached to a left parametrix and its remainder. -/
def canonicalPaper1Cest (S R : H →L[ℝ] V) : ℝ := max ‖S‖ ‖R‖

/-- The two fields supplied by the parametrix reduction for fixed `A` and `emb`. -/
structure Paper1CestReductionOutput (H V : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] H) (emb : V →L[ℝ] H) where
  Cest : ℝ
  apriori : APriori A emb Cest

/-- Construct both Paper 1 fields from the exact parametrix identity. -/
def paper1_cest_reduction (I : Paper1ParametrixReductionInput H V) :
    Paper1CestReductionOutput H V I.A I.emb where
  Cest := canonicalPaper1Cest I.S I.R
  apriori := SteklovSetup.apriori_of_parametrix I.emb I.S I.R I.hpar

@[simp] theorem paper1_cest_reduction_Cest (I : Paper1ParametrixReductionInput H V) :
    (paper1_cest_reduction I).Cest = max ‖I.S‖ ‖I.R‖ := rfl

/-! The next constructor fixes the operator to the exact Paper 1 form `S₁ + λ • emb`. -/

/-- Package a left parametrix for the Paper 1 operator `S₁ + λ • emb` without accepting either
the estimate constant or the a priori estimate as input. -/
def paper1_parametrix_reduction_input_of_operator
    (S1 emb : V →L[ℝ] H) (lam : ℝ) (S R : H →L[ℝ] V)
    (hpar : ∀ x, S ((S1 + lam • emb) x) = x + R (emb x)) :
    Paper1ParametrixReductionInput H V :=
  { A := S1 + lam • emb
    emb := emb
    S := S
    R := R
    hpar := hpar }

/-- Direct Paper 1 consumer: the parametrix constructor installs exactly `max ‖S‖ ‖R‖` and the
corresponding `APriori (S₁ + λ • emb) emb` proof. -/
theorem paper1_cest_reduction_consumer
    (S1 emb : V →L[ℝ] H) (lam : ℝ) (S R : H →L[ℝ] V)
    (hpar : ∀ x, S ((S1 + lam • emb) x) = x + R (emb x)) :
    let I := paper1_parametrix_reduction_input_of_operator S1 emb lam S R hpar
    let E := paper1_cest_reduction I
    E.Cest = max ‖S‖ ‖R‖ ∧ APriori (S1 + lam • emb) emb E.Cest := by
  dsimp [paper1_parametrix_reduction_input_of_operator, paper1_cest_reduction,
    canonicalPaper1Cest]
  exact ⟨rfl, SteklovSetup.apriori_of_parametrix emb S R hpar⟩

/-- Every pair of real spaces has a concrete identity-parametrix witness: `A = emb = S = id` and
`R = 0`.  This witnesses nonvacuity without assuming either target Paper 1 field. -/
theorem canonicalPaper1CestReduction_nonempty :
    Nonempty (Paper1ParametrixReductionInput ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  exact ⟨{ A := idMap
           emb := idMap
           S := idMap
           R := 0
           hpar := by intro x; simp [idMap] }⟩

end ParametrixReduction

/-! ## 1d. Dense-core extension of the Steklov symmetry -/

section DenseCoreSymmetry

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]

/-- The non-circular data for extending the Paper 1 symmetry identity from `H^(3/2)` to `H^1`.
The global symmetry field is intentionally absent: it is derived from the dense range and the
core identity by continuity in both variables. -/
structure Paper1S1SymmReductionInput (H V B32 : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32] where
  emb : V →L[ℝ] H
  S1 : V →L[ℝ] H
  i32 : B32 →L[ℝ] V
  dense_i32 : Dense (Set.range (i32 : B32 → V))
  core_symm : ∀ f g : B32,
    inner ℝ (emb (i32 f)) (S1 (i32 g)) =
      inner ℝ (S1 (i32 f)) (emb (i32 g))

/-- A symmetry identity on a dense core extends to all of `V` in the first variable. -/
theorem paper1_S1_symm_of_dense_core
    (P : Paper1S1SymmReductionInput H V B32) (u v : V) :
    inner ℝ (P.emb u) (P.S1 v) = inner ℝ (P.S1 u) (P.emb v) := by
  have hfirst : ∀ g : B32, ∀ u : V,
      inner ℝ (P.emb u) (P.S1 (P.i32 g)) =
        inner ℝ (P.S1 u) (P.emb (P.i32 g)) := by
    intro g u
    refine P.dense_i32.induction ?_ ?_ u
    · rintro _ ⟨f, rfl⟩
      exact P.core_symm f g
    · exact isClosed_eq (P.emb.continuous.inner continuous_const)
        (P.S1.continuous.inner continuous_const)
  refine P.dense_i32.induction ?_ ?_ v
  · rintro _ ⟨g, rfl⟩
    exact hfirst g u
  · exact isClosed_eq (continuous_const.inner P.S1.continuous)
      (continuous_const.inner P.emb.continuous)

/-- Direct Paper 1-shaped consumer for the dense-core symmetry reduction.  It accepts only the
`emb`, `S1`, `i32`, dense-range, and core-symmetry data, never field `S1_symm` itself. -/
theorem paper1_S1_symm_consumer
    (emb S1 : V →L[ℝ] H) (i32 : B32 →L[ℝ] V)
    (dense_i32 : Dense (Set.range (i32 : B32 → V)))
    (core_symm : ∀ f g : B32,
      inner ℝ (emb (i32 f)) (S1 (i32 g)) =
        inner ℝ (S1 (i32 f)) (emb (i32 g))) (u v : V) :
    inner ℝ (emb u) (S1 v) = inner ℝ (S1 u) (emb v) :=
  paper1_S1_symm_of_dense_core
    { emb := emb
      S1 := S1
      i32 := i32
      dense_i32 := dense_i32
      core_symm := core_symm } u v

/-- A concrete nonvacuity witness: on `B32 = V = H = ℝ`, take `i32 = emb = id` and `S1 = 0`.
The dense range and core identity are then immediate, without assuming global symmetry. -/
theorem canonicalPaper1S1SymmReduction_nonempty :
    Nonempty (Paper1S1SymmReductionInput ℝ ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hdense : Dense (Set.range (idMap : ℝ → ℝ)) := by
    change Dense (Set.range (id : ℝ → ℝ))
    simpa only [Set.range_id] using (dense_univ : Dense (Set.univ : Set ℝ))
  exact ⟨{ emb := idMap
           S1 := 0
           i32 := idMap
           dense_i32 := hdense
           core_symm := by intros; simp }⟩

end DenseCoreSymmetry

/-! ## 1e. Lower semiboundedness from a compact-collar decomposition -/

section CompactCollarLowerBound

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]

/-- Non-circular reduction data for Paper 1 fields 30 and 31.  On the dense boundary core,
`S1` splits into a term `Sc` whose quadratic form is nonnegative and a bounded `L²` remainder
`R`.  Neither the target constant, a global lower bound, `FormBddBelow`, nor sharp Gårding is
assumed.  The geometric compact-collar decomposition and its core nonnegativity are the remaining
analytic inputs. -/
structure Paper1CompactCollarLowerBoundInput (H V B32 : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32] where
  emb : V →L[ℝ] H
  S1 : V →L[ℝ] H
  i32 : B32 →L[ℝ] V
  dense_i32 : Dense (Set.range (i32 : B32 → V))
  Sc : B32 →L[ℝ] H
  R : H →L[ℝ] H
  core_decomp : ∀ f : B32,
    S1 (i32 f) = Sc f + R (emb (i32 f))
  core_nonneg : ∀ f : B32,
    0 ≤ inner ℝ (Sc f) (emb (i32 f))

namespace Paper1CompactCollarLowerBoundInput

/-- The Paper 1 lower-bound constant obtained from the bounded `L²` remainder. -/
def C0 (P : Paper1CompactCollarLowerBoundInput H V B32) : ℝ := ‖P.R‖

/-- The constructed constant is nonnegative. -/
theorem C0_nonneg (P : Paper1CompactCollarLowerBoundInput H V B32) : 0 ≤ P.C0 :=
  norm_nonneg _

/-- The exact global lower bound.  On the dense core it follows from nonnegativity of `Sc`,
Cauchy--Schwarz, and the operator-norm estimate for `R`; continuity then extends it to `V`. -/
theorem bddBelow (P : Paper1CompactCollarLowerBoundInput H V B32) (u : V) :
    -P.C0 * ‖P.emb u‖ ^ 2 ≤ inner ℝ (P.S1 u) (P.emb u) := by
  refine P.dense_i32.induction ?_ ?_ u
  · rintro _ ⟨f, rfl⟩
    let x : H := P.emb (P.i32 f)
    have hRnorm : ‖P.R x‖ ≤ ‖P.R‖ * ‖x‖ := P.R.le_opNorm x
    have hmul : ‖P.R x‖ * ‖x‖ ≤ (‖P.R‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hRnorm (norm_nonneg x)
    have hinner : -(‖P.R x‖ * ‖x‖) ≤ inner ℝ (P.R x) x :=
      neg_le_of_abs_le (abs_real_inner_le_norm (P.R x) x)
    have hRlower : -‖P.R‖ * ‖x‖ ^ 2 ≤ inner ℝ (P.R x) x := by
      calc
        -‖P.R‖ * ‖x‖ ^ 2 = -((‖P.R‖ * ‖x‖) * ‖x‖) := by ring
        _ ≤ -(‖P.R x‖ * ‖x‖) := neg_le_neg hmul
        _ ≤ inner ℝ (P.R x) x := hinner
    rw [P.core_decomp, inner_add_left]
    change -‖P.R‖ * ‖x‖ ^ 2 ≤ inner ℝ (P.Sc f) x + inner ℝ (P.R x) x
    have hSc : 0 ≤ inner ℝ (P.Sc f) x := P.core_nonneg f
    linarith
  · exact isClosed_le (by fun_prop) (by fun_prop)

end Paper1CompactCollarLowerBoundInput

/-- Direct Paper 1-shaped consumer for fields 30 and 31.  It exposes `C0 = ‖R‖` and the exact
global lower bound while accepting only the dense-core decomposition and core nonnegativity. -/
theorem paper1_C0_bddBelow_consumer
    (emb S1 : V →L[ℝ] H) (i32 : B32 →L[ℝ] V)
    (dense_i32 : Dense (Set.range (i32 : B32 → V)))
    (Sc : B32 →L[ℝ] H) (R : H →L[ℝ] H)
    (core_decomp : ∀ f : B32, S1 (i32 f) = Sc f + R (emb (i32 f)))
    (core_nonneg : ∀ f : B32, 0 ≤ inner ℝ (Sc f) (emb (i32 f))) :
    let P : Paper1CompactCollarLowerBoundInput H V B32 :=
      { emb := emb
        S1 := S1
        i32 := i32
        dense_i32 := dense_i32
        Sc := Sc
        R := R
        core_decomp := core_decomp
        core_nonneg := core_nonneg }
    P.C0 = ‖R‖ ∧ ∀ u : V,
      -P.C0 * ‖emb u‖ ^ 2 ≤ inner ℝ (S1 u) (emb u) := by
  dsimp only
  exact ⟨rfl, fun u ↦ Paper1CompactCollarLowerBoundInput.bddBelow _ u⟩

/-- A concrete nonvacuity witness: on `B32 = V = H = ℝ`, both the Steklov operator and its
core decomposition terms vanish, while both structural maps are the identity. -/
theorem canonicalPaper1CompactCollarLowerBound_nonempty :
    Nonempty (Paper1CompactCollarLowerBoundInput ℝ ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hdense : Dense (Set.range (idMap : ℝ → ℝ)) := by
    change Dense (Set.range (id : ℝ → ℝ))
    simpa only [Set.range_id] using (dense_univ : Dense (Set.univ : Set ℝ))
  exact ⟨{ emb := idMap
           S1 := 0
           i32 := idMap
           dense_i32 := hdense
           Sc := 0
           R := 0
           core_decomp := by intros; simp
           core_nonneg := by intros; simp }⟩

end CompactCollarLowerBound

/-! ## 1f. Bounded extension of the core Steklov map -/

section S1Extension

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]

/-- The non-circular data for extending the Paper 1 core Steklov map to `V`.
The target map `S1` is intentionally absent: `S1` is constructed by
`LinearMap.extendOfNorm` from the core map, the dense range, and its norm estimate. -/
structure Paper1S1ExtensionReductionInput (H V B32 : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] where
  i32 : B32 →L[ℝ] V
  i32_injective : Function.Injective (i32 : B32 → V)
  dense_i32 : Dense (Set.range (i32 : B32 → V))
  coreS : B32 →ₗ[ℝ] H
  C : ℝ
  coreS_bound : ∀ f : B32, ‖coreS f‖ ≤ C * ‖i32 f‖

/-- The named bounded extension supplied by a core Steklov map and its estimate. -/
noncomputable def Paper1S1ExtensionReductionInput.S1
    (P : Paper1S1ExtensionReductionInput H V B32) : V →L[ℝ] H :=
  P.coreS.extendOfNorm (P.i32 : B32 →ₗ[ℝ] V)

@[simp]
theorem Paper1S1ExtensionReductionInput.S1_restrict
    (P : Paper1S1ExtensionReductionInput H V B32) (f : B32) :
    P.S1 (P.i32 f) = P.coreS f := by
  dsimp [Paper1S1ExtensionReductionInput.S1]
  apply LinearMap.extendOfNorm_eq
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_i32
  · exact ⟨P.C, P.coreS_bound⟩

/-- Uniqueness of the bounded extension among continuous linear maps with the same core
restriction. -/
theorem Paper1S1ExtensionReductionInput.S1_unique
    (P : Paper1S1ExtensionReductionInput H V B32) (T : V →L[ℝ] H)
    (hT : ∀ f : B32, T (P.i32 f) = P.coreS f) : P.S1 = T := by
  change P.coreS.extendOfNorm (P.i32 : B32 →ₗ[ℝ] V) = T
  refine LinearMap.extendOfNorm_unique
    (f := P.coreS) (e := (P.i32 : B32 →ₗ[ℝ] V)) (g := T) ?_ P.C P.coreS_bound ?_
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_i32
  · ext f
    exact hT f

/-- Direct Paper 1-shaped consumer: the constructed map has the exact `S1` field type and core
restriction, and it is the unique continuous extension. It accepts no `S1` or extension theorem
as input. -/
theorem paper1_S1_extension_consumer
    (i32 : B32 →L[ℝ] V) (i32_injective : Function.Injective (i32 : B32 → V))
    (dense_i32 : Dense (Set.range (i32 : B32 → V))) (coreS : B32 →ₗ[ℝ] H)
    (C : ℝ) (coreS_bound : ∀ f : B32, ‖coreS f‖ ≤ C * ‖i32 f‖) :
    let P : Paper1S1ExtensionReductionInput H V B32 :=
      { i32 := i32
        i32_injective := i32_injective
        dense_i32 := dense_i32
        coreS := coreS
        C := C
        coreS_bound := coreS_bound }
    (∀ f : B32, P.S1 (i32 f) = coreS f) ∧
      ∀ T : V →L[ℝ] H, (∀ f : B32, T (i32 f) = coreS f) → P.S1 = T := by
  dsimp
  constructor
  · intro f
    exact Paper1S1ExtensionReductionInput.S1_restrict _ f
  · intro T hT
    exact Paper1S1ExtensionReductionInput.S1_unique _ T hT

/-- A concrete nonvacuity witness: on `B32 = V = H = ℝ`, use the identity inclusion and zero
core map. The estimate has constant zero, and the resulting extension is the zero map. -/
theorem canonicalPaper1S1ExtensionReduction_nonempty :
    Nonempty (Paper1S1ExtensionReductionInput ℝ ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hinjective : Function.Injective (idMap : ℝ → ℝ) := by
    change Function.Injective (id : ℝ → ℝ)
    exact Function.injective_id
  have hdense : Dense (Set.range (idMap : ℝ → ℝ)) := by
    change Dense (Set.range (id : ℝ → ℝ))
    simpa only [Set.range_id] using (dense_univ : Dense (Set.univ : Set ℝ))
  exact ⟨{ i32 := idMap
           i32_injective := hinjective
           dense_i32 := hdense
           coreS := 0
           C := 0
           coreS_bound := by intros; simp }⟩

end S1Extension

/-! ## 1g. Compatibility of the constructed Steklov extension with the geometric core -/

section S1Compatibility

variable {H V B32 B12 W2 W0 : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]

/-- The non-circular input for the restriction identity of field 28.  The global map `S1`
and the desired compatibility are both absent: `extension.S1` is constructed from the bounded
dense core in `Paper1S1ExtensionReductionInput`, while `core_compat` is only the geometric
identity on that core for a normalized harmonic extension. -/
structure Paper1S1CompatReductionInput
    (H V B32 B12 W2 W0 : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] where
  extension : Paper1S1ExtensionReductionInput H V B32
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  conormal : W2 →L[ℝ] B12
  j32 : B32 →L[ℝ] B12
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  i12 : B12 →L[ℝ] H
  core_compat : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
    (∀ i, -bdry (tr ((xco i : W2))) (conormal u + j32 (tr u)) = 0) →
    extension.coreS f = i12 (conormal u)

/-- Field 28 follows by first restricting the constructed dense extension to its core and then
using the geometric normalized-conormal identity there. -/
theorem paper1_S1_compat_of_core
    (P : Paper1S1CompatReductionInput H V B32 B12 W2 W0)
    (f : B32) (u : W2) (hu : P.lap u = 0) (htr : P.tr u = f)
    (hnorm : ∀ i,
      -P.bdry (P.tr ((P.xco i : W2))) (P.conormal u + P.j32 (P.tr u)) = 0) :
    P.extension.S1 (P.extension.i32 f) = P.i12 (P.conormal u) := by
  rw [P.extension.S1_restrict]
  exact P.core_compat f u hu htr hnorm

/-- Direct Paper 1-shaped consumer.  It accepts neither a global `S1` nor `S1_compat`: the
operator is the bounded dense extension and only the geometric identity on the core is assumed. -/
theorem paper1_S1_compat_consumer
    (extension : Paper1S1ExtensionReductionInput H V B32)
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) (conormal : W2 →L[ℝ] B12)
    (j32 : B32 →L[ℝ] B12) (bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ)
    (xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) (i12 : B12 →L[ℝ] H)
    (core_compat : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr ((xco i : W2))) (conormal u + j32 (tr u)) = 0) →
      extension.coreS f = i12 (conormal u)) :
    ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr ((xco i : W2))) (conormal u + j32 (tr u)) = 0) →
      extension.S1 (extension.i32 f) = i12 (conormal u) := by
  intro f u hu htr hnorm
  exact paper1_S1_compat_of_core
    { extension := extension
      lap := lap
      tr := tr
      conormal := conormal
      j32 := j32
      bdry := bdry
      xco := xco
      i12 := i12
      core_compat := core_compat }
    f u hu htr hnorm

/-- A concrete nonvacuity witness on real scalars: the core inclusion is the identity and every
geometric map and core Steklov map is zero. -/
theorem canonicalPaper1S1CompatReduction_nonempty :
    Nonempty (Paper1S1CompatReductionInput ℝ ℝ ℝ ℝ ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hinjective : Function.Injective (idMap : ℝ → ℝ) := by
    change Function.Injective (id : ℝ → ℝ)
    exact Function.injective_id
  have hdense : Dense (Set.range (idMap : ℝ → ℝ)) := by
    change Dense (Set.range (id : ℝ → ℝ))
    simpa only [Set.range_id] using (dense_univ : Dense (Set.univ : Set ℝ))
  let extension : Paper1S1ExtensionReductionInput ℝ ℝ ℝ :=
    { i32 := idMap
      i32_injective := hinjective
      dense_i32 := hdense
      coreS := 0
      C := 0
      coreS_bound := by intros; simp }
  exact ⟨{ extension := extension
           lap := 0
           tr := 0
           conormal := 0
           j32 := 0
           bdry := 0
           xco := fun _ ↦ ⟨0, by simp⟩
           i12 := 0
           core_compat := by
             intros
             change (0 : ℝ) = 0
             rfl }⟩

end S1Compatibility

/-! ## 1h. Trace and conormal maps from bounded dense-core data -/

section TraceConormalExtension

variable {Core W2 B32 B12 : Type*}
  [NormedAddCommGroup Core] [NormedSpace ℝ Core]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12] [CompleteSpace B12]

/-- The non-circular functional-analytic input for the Paper 1 trace and conormal fields.
Only algebraic maps on a dense core and their estimates in the ambient `W2` norm are supplied;
neither global boundary operator is an input.  The geometric work needed to instantiate this
record is deliberately left visible. -/
structure Paper1TraceConormalExtensionInput
    (Core W2 B32 B12 : Type*)
    [NormedAddCommGroup Core] [NormedSpace ℝ Core]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12] [CompleteSpace B12] where
  coreToW2 : Core →L[ℝ] W2
  dense_core : Dense (Set.range (coreToW2 : Core → W2))
  coreTr : Core →ₗ[ℝ] B32
  coreConormal : Core →ₗ[ℝ] B12
  coreTr_bound : ∃ C : ℝ, ∀ u : Core, ‖coreTr u‖ ≤ C * ‖coreToW2 u‖
  coreConormal_bound : ∃ C : ℝ, ∀ u : Core, ‖coreConormal u‖ ≤ C * ‖coreToW2 u‖

namespace Paper1TraceConormalExtensionInput

/-- The unique bounded trace map extending the supplied dense-core trace. -/
noncomputable def tr (P : Paper1TraceConormalExtensionInput Core W2 B32 B12) :
    W2 →L[ℝ] B32 :=
  P.coreTr.extendOfNorm (P.coreToW2 : Core →ₗ[ℝ] W2)

/-- The unique bounded conormal map extending the supplied dense-core conormal. -/
noncomputable def conormal (P : Paper1TraceConormalExtensionInput Core W2 B32 B12) :
    W2 →L[ℝ] B12 :=
  P.coreConormal.extendOfNorm (P.coreToW2 : Core →ₗ[ℝ] W2)

/-- The constructed global trace has exactly the prescribed action on the dense core. -/
theorem tr_restrict (P : Paper1TraceConormalExtensionInput Core W2 B32 B12) (u : Core) :
    P.tr (P.coreToW2 u) = P.coreTr u := by
  dsimp only [tr]
  apply LinearMap.extendOfNorm_eq
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_core
  · exact P.coreTr_bound

/-- The constructed global conormal has exactly the prescribed action on the dense core. -/
theorem conormal_restrict (P : Paper1TraceConormalExtensionInput Core W2 B32 B12) (u : Core) :
    P.conormal (P.coreToW2 u) = P.coreConormal u := by
  dsimp only [conormal]
  apply LinearMap.extendOfNorm_eq
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_core
  · exact P.coreConormal_bound

/-- Any continuous trace agreeing with the core trace is the constructed extension. -/
theorem tr_unique (P : Paper1TraceConormalExtensionInput Core W2 B32 B12)
    (T : W2 →L[ℝ] B32) (hT : ∀ u : Core, T (P.coreToW2 u) = P.coreTr u) :
    P.tr = T := by
  rcases P.coreTr_bound with ⟨C, hC⟩
  change P.coreTr.extendOfNorm (P.coreToW2 : Core →ₗ[ℝ] W2) = T
  refine LinearMap.extendOfNorm_unique ?_ C hC T ?_
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_core
  · ext u
    exact hT u

/-- Any continuous conormal agreeing with the core conormal is the constructed extension. -/
theorem conormal_unique (P : Paper1TraceConormalExtensionInput Core W2 B32 B12)
    (N : W2 →L[ℝ] B12) (hN : ∀ u : Core, N (P.coreToW2 u) = P.coreConormal u) :
    P.conormal = N := by
  rcases P.coreConormal_bound with ⟨C, hC⟩
  change P.coreConormal.extendOfNorm (P.coreToW2 : Core →ₗ[ℝ] W2) = N
  refine LinearMap.extendOfNorm_unique ?_ C hC N ?_
  · simpa only [DenseRange, ContinuousLinearMap.coe_coe] using P.dense_core
  · ext u
    exact hN u

end Paper1TraceConormalExtensionInput

/-- Direct Paper 1-shaped consumer for fields 2 and 3.  It exposes maps of exactly the field
types, their prescribed core restrictions, and uniqueness, while accepting neither global map. -/
theorem paper1_trace_conormal_extension_consumer
    (coreToW2 : Core →L[ℝ] W2)
    (dense_core : Dense (Set.range (coreToW2 : Core → W2)))
    (coreTr : Core →ₗ[ℝ] B32) (coreConormal : Core →ₗ[ℝ] B12)
    (coreTr_bound : ∃ C : ℝ, ∀ u : Core, ‖coreTr u‖ ≤ C * ‖coreToW2 u‖)
    (coreConormal_bound : ∃ C : ℝ, ∀ u : Core,
      ‖coreConormal u‖ ≤ C * ‖coreToW2 u‖) :
    let P : Paper1TraceConormalExtensionInput Core W2 B32 B12 :=
      { coreToW2 := coreToW2
        dense_core := dense_core
        coreTr := coreTr
        coreConormal := coreConormal
        coreTr_bound := coreTr_bound
        coreConormal_bound := coreConormal_bound }
    (∀ u : Core, P.tr (coreToW2 u) = coreTr u) ∧
      (∀ u : Core, P.conormal (coreToW2 u) = coreConormal u) ∧
      (∀ T : W2 →L[ℝ] B32, (∀ u : Core, T (coreToW2 u) = coreTr u) → P.tr = T) ∧
      ∀ N : W2 →L[ℝ] B12,
        (∀ u : Core, N (coreToW2 u) = coreConormal u) → P.conormal = N := by
  dsimp
  exact ⟨fun u ↦ Paper1TraceConormalExtensionInput.tr_restrict _ u,
    fun u ↦ Paper1TraceConormalExtensionInput.conormal_restrict _ u,
    fun T hT ↦ Paper1TraceConormalExtensionInput.tr_unique _ T hT,
    fun N hN ↦ Paper1TraceConormalExtensionInput.conormal_unique _ N hN⟩

/-- A concrete nonvacuity witness: the dense core inclusion is the identity on `ℝ`, and both
core boundary operators are zero. -/
theorem canonicalPaper1TraceConormalExtension_nonempty :
    Nonempty (Paper1TraceConormalExtensionInput ℝ ℝ ℝ ℝ) := by
  let idMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hdense : Dense (Set.range (idMap : ℝ → ℝ)) := by
    change Dense (Set.range (id : ℝ → ℝ))
    simpa only [Set.range_id] using (dense_univ : Dense (Set.univ : Set ℝ))
  exact ⟨{ coreToW2 := idMap
           dense_core := hdense
           coreTr := 0
           coreConormal := 0
           coreTr_bound := ⟨0, by intros; simp⟩
           coreConormal_bound := ⟨0, by intros; simp⟩ }⟩

end TraceConormalExtension

/-! ## 1i. Dirichlet-kernel dimension from the Fredholm index -/

section DirichletKernelFinrank

variable {W2 W0 B32 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]

/-- The combined Dirichlet operator `(Δ_g, Tr)`. -/
def paper1DirichletOperator (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) :
    W2 →L[ℝ] (W0 × B32) :=
  lap.prod tr

@[simp] theorem paper1DirichletOperator_apply
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) (u : W2) :
    paper1DirichletOperator lap tr u = (lap u, tr u) := rfl

/-- The paper writes the Dirichlet kernel as the kernel of the trace restricted to harmonic
functions.  Algebraically this is the kernel of the combined operator `(Δ_g, Tr)`. -/
def paper1DirichletKernelEquiv (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) :
    ↥(LinearMap.ker
        ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0)))) ≃ₗ[ℝ]
      ↥(LinearMap.ker (paper1DirichletOperator lap tr : W2 →ₗ[ℝ] (W0 × B32))) where
  toFun u :=
    ⟨u.1.1, by
      apply LinearMap.mem_ker.mpr
      apply Prod.ext
      · exact LinearMap.mem_ker.mp u.1.2
      · exact LinearMap.mem_ker.mp u.2⟩
  invFun u :=
    ⟨⟨u.1, by
        apply LinearMap.mem_ker.mpr
        have hu := LinearMap.mem_ker.mp u.2
        exact congrArg Prod.fst hu⟩,
      by
        apply LinearMap.mem_ker.mpr
        have hu := LinearMap.mem_ker.mp u.2
        exact congrArg Prod.snd hu⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv u := by
    apply Subtype.ext
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

/-- Non-circular reduction data for field 11.  The desired kernel dimension is absent.  The two
analytic inputs are instead the paper's separately tracked surjectivity of `(Δ_g, Tr)` and the
Lockhart--McOwen computation that this Fredholm operator has index three. -/
structure Paper1DirichletIndexReductionInput (W2 W0 B32 : Type*)
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] where
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  dirichlet_surjective :
    Function.Surjective (paper1DirichletOperator lap tr : W2 → W0 × B32)
  dirichlet_index : SteklovLean.Index.index (paper1DirichletOperator lap tr) = 3

/-- Surjectivity kills the cokernel, so index three is exactly dimension three of the combined
Dirichlet kernel; the explicit equivalence above then gives the paper's nested kernel statement. -/
theorem paper1_finrank_Kdir_of_dirichlet_index
    (P : Paper1DirichletIndexReductionInput W2 W0 B32) :
    finrank ℝ ↥(LinearMap.ker
      ((P.tr : W2 →ₗ[ℝ] B32).domRestrict
        (LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)))) = 3 := by
  let D : W2 →L[ℝ] (W0 × B32) := paper1DirichletOperator P.lap P.tr
  have hsurj : Function.Surjective (D : W2 → W0 × B32) := P.dirichlet_surjective
  have hrange : LinearMap.range (D : W2 →ₗ[ℝ] (W0 × B32)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hsub : Subsingleton ((W0 × B32) ⧸ LinearMap.range (D : W2 →ₗ[ℝ] (W0 × B32))) := by
    constructor
    intro a b
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        refine (Submodule.Quotient.eq _).2 ?_
        rw [hrange]
        exact Submodule.mem_top
  have hcoker :
      finrank ℝ ((W0 × B32) ⧸ LinearMap.range (D : W2 →ₗ[ℝ] (W0 × B32))) = 0 :=
    Module.finrank_zero_iff.mpr hsub
  have hindex : SteklovLean.Index.index D = 3 := P.dirichlet_index
  have hker : finrank ℝ ↥(LinearMap.ker (D : W2 →ₗ[ℝ] (W0 × B32))) = 3 := by
    rw [SteklovLean.Index.index_def, hcoker] at hindex
    omega
  rw [LinearEquiv.finrank_eq (paper1DirichletKernelEquiv P.lap P.tr)]
  exact hker

/-- Direct Paper 1-shaped consumer.  It accepts no kernel-dimension hypothesis. -/
theorem paper1_finrank_Kdir_consumer
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32)
    (dirichlet_surjective :
      Function.Surjective (paper1DirichletOperator lap tr : W2 → W0 × B32))
    (dirichlet_index : SteklovLean.Index.index (paper1DirichletOperator lap tr) = 3) :
    finrank ℝ ↥(LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict
        (LinearMap.ker (lap : W2 →ₗ[ℝ] W0)))) = 3 :=
  paper1_finrank_Kdir_of_dirichlet_index
    { lap := lap
      tr := tr
      dirichlet_surjective := dirichlet_surjective
      dirichlet_index := dirichlet_index }

/-- A concrete finite-dimensional witness: the zero Dirichlet operator from `ℝ³` to the zero
product space is onto and has index three. -/
theorem canonicalPaper1DirichletIndexReduction_nonempty :
    Nonempty (Paper1DirichletIndexReductionInput (Fin 3 → ℝ) (Fin 0 → ℝ) (Fin 0 → ℝ)) := by
  let lap : (Fin 3 → ℝ) →L[ℝ] (Fin 0 → ℝ) := 0
  let tr : (Fin 3 → ℝ) →L[ℝ] (Fin 0 → ℝ) := 0
  refine ⟨{ lap := lap
            tr := tr
            dirichlet_surjective := ?_
            dirichlet_index := ?_ }⟩
  · intro y
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hD : paper1DirichletOperator lap tr =
        (0 : (Fin 3 → ℝ) →L[ℝ] ((Fin 0 → ℝ) × (Fin 0 → ℝ))) := by
      ext u <;> rfl
    rw [hD]
    have hker : finrank ℝ ↥(LinearMap.ker
        (0 : (Fin 3 → ℝ) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) = 3 := by
      rw [LinearMap.ker_zero, finrank_top]
      simp
    have hcoker : finrank ℝ (((Fin 0 → ℝ) × (Fin 0 → ℝ)) ⧸ LinearMap.range
        (0 : (Fin 3 → ℝ) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) = 0 :=
      Module.finrank_zero_iff.mpr inferInstance
    rw [SteklovLean.Index.index_def]
    change (finrank ℝ ↥(LinearMap.ker
        (0 : (Fin 3 → ℝ) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) : ℤ) -
      (finrank ℝ (((Fin 0 → ℝ) × (Fin 0 → ℝ)) ⧸ LinearMap.range
        (0 : (Fin 3 → ℝ) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) : ℤ) = 3
    rw [hker, hcoker]
    norm_num

end DirichletKernelFinrank

/-! ## 1j. Injectivity of asymptotic data on the Dirichlet kernel -/

section QInjKdirReduction

variable {W2 W0 B32 Adata : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [AddCommGroup Adata] [Module ℝ Adata]

/-- Non-circular reduction data for field 12.  Vanishing asymptotic data first improves a
harmonic field into an independently specified faster-weight submodule.  Uniqueness is then a
global Dirichlet theorem for every harmonic, zero-trace element of that submodule; it does not
mention `q` and therefore does not conceal the desired injectivity statement. -/
structure Paper1QInjKdirReductionInput (W2 W0 B32 Adata : Type*)
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [AddCommGroup Adata] [Module ℝ Adata] where
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata
  faster : Submodule ℝ W2
  dataZero_mem_faster :
    ∀ u : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q u = 0 → (u : W2) ∈ faster
  faster_dirichlet_unique :
    ∀ v : faster, lap (v : W2) = 0 → tr (v : W2) = 0 → v = 0

/-- A zero-data Dirichlet harmonic field lies in the faster space, where the independent
Dirichlet uniqueness theorem forces it to vanish.  This is exactly field 12's proposition. -/
theorem paper1_q_inj_Kdir_of_faster_unique
    (P : Paper1QInjKdirReductionInput W2 W0 B32 Adata) :
    ∀ u ∈ LinearMap.ker
      ((P.tr : W2 →ₗ[ℝ] B32).domRestrict
        (LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))),
      P.q u = 0 → u = 0 := by
  intro u hu hq
  let v : P.faster := ⟨(u : W2), P.dataZero_mem_faster u hq⟩
  have hvLap : P.lap (v : W2) = 0 := by
    exact LinearMap.mem_ker.mp u.property
  have hvTr : P.tr (v : W2) = 0 := by
    have huTr := LinearMap.mem_ker.mp hu
    exact huTr
  have hv : v = 0 := P.faster_dirichlet_unique v hvLap hvTr
  have hvVal : (v : W2) = 0 := congrArg Subtype.val hv
  apply Subtype.ext
  simpa [v] using hvVal

/-- Direct Paper 1-shaped consumer.  It accepts neither injectivity of `q` nor any premise
equivalent to `q u = 0 → u = 0`. -/
theorem paper1_q_inj_Kdir_consumer
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32)
    (q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata)
    (faster : Submodule ℝ W2)
    (dataZero_mem_faster :
      ∀ u : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q u = 0 → (u : W2) ∈ faster)
    (faster_dirichlet_unique :
      ∀ v : faster, lap (v : W2) = 0 → tr (v : W2) = 0 → v = 0) :
    ∀ u ∈ LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict
        (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))),
      q u = 0 → u = 0 :=
  paper1_q_inj_Kdir_of_faster_unique
    { lap := lap
      tr := tr
      q := q
      faster := faster
      dataZero_mem_faster := dataZero_mem_faster
      faster_dirichlet_unique := faster_dirichlet_unique }

/-- A concrete witness in which `q` is the zero map on the whole harmonic space.  The Dirichlet
kernel is nevertheless trivial because the trace is the identity, so uniqueness comes solely
from the trace condition and not from hidden injectivity of `q`. -/
theorem canonicalPaper1QInjKdirReduction_nonempty :
    Nonempty (Paper1QInjKdirReductionInput ℝ ℝ ℝ ℝ) := by
  let lap : ℝ →L[ℝ] ℝ := 0
  let tr : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let q : ↥(LinearMap.ker (lap : ℝ →ₗ[ℝ] ℝ)) →ₗ[ℝ] ℝ := 0
  refine ⟨{ lap := lap
            tr := tr
            q := q
            faster := ⊤
            dataZero_mem_faster := ?_
            faster_dirichlet_unique := ?_ }⟩
  · intro u hu
    exact Submodule.mem_top
  · intro v hvLap hvTr
    apply Subtype.ext
    simpa [tr] using hvTr

end QInjKdirReduction

/-! ## 1k. Exterior free-boundary conormal orientation -/

section FBReduction

/-- Two collinear unit vectors with a strictly negative proportionality factor point in
opposite directions.  This is the abstract sign argument behind the exterior free-boundary
identity: unit length removes the magnitude of the factor, while its sign selects `-x` rather
than `x`. -/
theorem oriented_unit_collinear_eq_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {position outwardConormal : E} {scale : ℝ}
    (position_unit : ‖position‖ = 1)
    (outwardConormal_unit : ‖outwardConormal‖ = 1)
    (collinear : outwardConormal = scale • position)
    (scale_neg : scale < 0) :
    outwardConormal = -position := by
  have scale_norm : ‖scale‖ = 1 := by
    calc
      ‖scale‖ = ‖scale‖ * ‖position‖ := by rw [position_unit, mul_one]
      _ = ‖scale • position‖ := (norm_smul scale position).symm
      _ = ‖outwardConormal‖ := by rw [collinear]
      _ = 1 := outwardConormal_unit
  have scale_abs : |scale| = 1 := by
    simpa [Real.norm_eq_abs] using scale_norm
  have scale_eq : scale = -1 := by
    rw [abs_of_neg scale_neg] at scale_abs
    linarith
  calc
    outwardConormal = scale • position := collinear
    _ = (-1 : ℝ) • position := by rw [scale_eq]
    _ = -position := neg_one_smul ℝ position

variable {Boundary E W2 W0 B32 B12 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]

/-- Non-circular reduction data for field 14.  The coordinate functions are supplied
independently as harmonic fields.  The geometric part records that the boundary position and
outward conormal are unit, collinear, and have negative relative orientation; a linear coordinate
reading then transports the resulting vector identity to the exact boundary Sobolev spaces.
No free-boundary coordinate identity is assumed. -/
structure Paper1FBReductionInput (Boundary E W2 W0 B32 B12 : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12] where
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  conormal : W2 →L[ℝ] B12
  j32 : B32 →L[ℝ] B12
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  position : Boundary → E
  outwardConormal : Boundary → E
  scale : Boundary → ℝ
  position_unit : ∀ p, ‖position p‖ = 1
  outwardConormal_unit : ∀ p, ‖outwardConormal p‖ = 1
  collinear : ∀ p, outwardConormal p = scale p • position p
  scale_neg : ∀ p, scale p < 0
  coordinateReading : (Boundary → E) →ₗ[ℝ] (Fin 3 → B12)
  trace_coordinate_reading :
    ∀ i, coordinateReading position i = j32 (tr ((xco i : W2)))
  conormal_coordinate_reading :
    ∀ i, conormal ((xco i : W2)) = coordinateReading outwardConormal i

/-- The geometric hypotheses determine the exterior sign pointwise on the boundary. -/
theorem Paper1FBReductionInput.outwardConormal_eq_neg_position
    (P : Paper1FBReductionInput Boundary E W2 W0 B32 B12) :
    P.outwardConormal = -P.position := by
  funext p
  exact oriented_unit_collinear_eq_neg
    (P.position_unit p) (P.outwardConormal_unit p) (P.collinear p) (P.scale_neg p)

/-- The pointwise exterior orientation, read in each ambient coordinate, gives exactly field 14's
boundary Sobolev identity. -/
theorem paper1_fb_of_oriented_unit_collinear
    (P : Paper1FBReductionInput Boundary E W2 W0 B32 B12) :
    ∀ i, P.conormal ((P.xco i : W2)) = -(P.j32 (P.tr ((P.xco i : W2)))) := by
  intro i
  calc
    P.conormal ((P.xco i : W2)) = P.coordinateReading P.outwardConormal i :=
      P.conormal_coordinate_reading i
    _ = P.coordinateReading (-P.position) i := by
      rw [P.outwardConormal_eq_neg_position]
    _ = -(P.coordinateReading P.position i) := by simp
    _ = -(P.j32 (P.tr ((P.xco i : W2)))) := by rw [P.trace_coordinate_reading i]

/-- Direct consumer exposing the exact `Paper1AnalyticInput.fb` proposition without accepting
that proposition, or an equivalent coordinate sign identity, as input. -/
theorem paper1_fb_consumer
    (P : Paper1FBReductionInput Boundary E W2 W0 B32 B12) :
    ∀ i, P.conormal ((P.xco i : W2)) = -(P.j32 (P.tr ((P.xco i : W2)))) :=
  paper1_fb_of_oriented_unit_collinear P

/-- A concrete nonzero real/one-point-boundary witness.  The harmonic coordinates are all `1`, the
position is `1`, the outward conormal is `-1`, and coordinate readings are evaluation at the
unique boundary point. -/
theorem canonicalPaper1FBReduction_nonempty :
    Nonempty (Paper1FBReductionInput Unit ℝ ℝ ℝ ℝ ℝ) := by
  let lap : ℝ →L[ℝ] ℝ := 0
  let tr : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let conormal : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  let j32 : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let xco : Fin 3 → ↥(LinearMap.ker (lap : ℝ →ₗ[ℝ] ℝ)) :=
    fun _ ↦ ⟨1, by simp [lap]⟩
  let position : Unit → ℝ := fun _ ↦ 1
  let outwardConormal : Unit → ℝ := fun _ ↦ -1
  let scale : Unit → ℝ := fun _ ↦ -1
  let coordinateReading : (Unit → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v _ ↦ v ()
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  refine ⟨{ lap := lap
            tr := tr
            conormal := conormal
            j32 := j32
            xco := xco
            position := position
            outwardConormal := outwardConormal
            scale := scale
            position_unit := ?_
            outwardConormal_unit := ?_
            collinear := ?_
            scale_neg := ?_
            coordinateReading := coordinateReading
            trace_coordinate_reading := ?_
            conormal_coordinate_reading := ?_ }⟩
  · intro p
    simp [position]
  · intro p
    simp [outwardConormal]
  · intro p
    simp [outwardConormal, scale, position]
  · intro p
    simp [scale]
  · intro i
    simp [coordinateReading, position, j32, tr, xco]
  · intro i
    simp [conormal, xco, coordinateReading, outwardConormal]

end FBReduction

/-! ## 1l. Coordinate trace independence from Cauchy uniqueness -/

section CoordinateTraceIndependence

variable {Boundary E W2 W0 B32 B12 V Adata : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup Adata] [Module ℝ Adata]

/-- Non-circular reduction data for field 38.  The exact free-boundary identity is obtained from
the field-14 reduction package, coordinate asymptotic data are independently known to be linearly
independent, and Cauchy uniqueness is a generic statement about every harmonic field with zero
trace and zero conormal derivative.  Neither trace independence nor field 38 is assumed. -/
structure Paper1CoordTracesIndepReductionInput
    (Boundary E W2 W0 B32 B12 V Adata : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Adata] [Module ℝ Adata] where
  fbInput : Paper1FBReductionInput Boundary E W2 W0 B32 B12
  q : ↥(LinearMap.ker (fbInput.lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata
  q_xco_indep : LinearIndependent ℝ (fun i ↦ q (fbInput.xco i))
  i32 : B32 →L[ℝ] V
  i32_injective : Function.Injective (i32 : B32 → V)
  harmonic_boundary_cauchy_unique :
    ∀ u : ↥(LinearMap.ker (fbInput.lap : W2 →ₗ[ℝ] W0)),
      fbInput.tr (u : W2) = 0 → fbInput.conormal (u : W2) = 0 → u = 0

/-- A zero linear combination of coordinate traces gives a harmonic field with zero trace.
The exact free-boundary identity makes its conormal derivative zero as well, so Cauchy uniqueness
kills the field; independence of its asymptotic data then kills every coefficient. -/
theorem paper1_coordinate_traces_linearIndependent
    (P : Paper1CoordTracesIndepReductionInput Boundary E W2 W0 B32 B12 V Adata) :
    LinearIndependent ℝ
      (fun i ↦ P.fbInput.tr ((P.fbInput.xco i : W2))) := by
  rw [Fintype.linearIndependent_iff]
  intro c htr i
  let u : ↥(LinearMap.ker (P.fbInput.lap : W2 →ₗ[ℝ] W0)) :=
    ∑ j, c j • P.fbInput.xco j
  have huTr : P.fbInput.tr (u : W2) = 0 := by
    simpa [u, map_sum] using htr
  have huConormal : P.fbInput.conormal (u : W2) = 0 := by
    calc
      P.fbInput.conormal (u : W2) =
          ∑ j, c j • P.fbInput.conormal ((P.fbInput.xco j : W2)) := by
            simp [u, map_sum]
      _ = ∑ j, c j • (-(P.fbInput.j32
          (P.fbInput.tr ((P.fbInput.xco j : W2))))) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [paper1_fb_of_oriented_unit_collinear P.fbInput j]
      _ = -(P.fbInput.j32 (P.fbInput.tr (u : W2))) := by
            simp [u, map_sum]
      _ = 0 := by rw [huTr]; simp
  have hu : u = 0 := P.harmonic_boundary_cauchy_unique u huTr huConormal
  have hq : ∑ j, c j • P.q (P.fbInput.xco j) = 0 := by
    calc
      ∑ j, c j • P.q (P.fbInput.xco j) = P.q u := by simp [u, map_sum]
      _ = 0 := by rw [hu]; simp
  exact (Fintype.linearIndependent_iff.mp P.q_xco_indep c hq i)

/-- Injectivity of the `H^{3/2} → H¹` inclusion transports the trace independence to the exact
family required by field 38. -/
theorem paper1_coord_traces_indep_of_cauchy_unique
    (P : Paper1CoordTracesIndepReductionInput Boundary E W2 W0 B32 B12 V Adata) :
    LinearIndependent ℝ
      (fun i ↦ P.i32 (P.fbInput.tr ((P.fbInput.xco i : W2)))) := by
  have htrace := paper1_coordinate_traces_linearIndependent P
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hsumTrace :
      ∑ j, c j • P.fbInput.tr ((P.fbInput.xco j : W2)) = 0 := by
    apply P.i32_injective
    simpa [map_sum] using hsum
  exact (Fintype.linearIndependent_iff.mp htrace c hsumTrace i)

/-- Direct consumer with exactly the `Paper1AnalyticInput.coord_traces_indep` conclusion. -/
theorem paper1_coord_traces_indep_consumer
    (P : Paper1CoordTracesIndepReductionInput Boundary E W2 W0 B32 B12 V Adata) :
    LinearIndependent ℝ
      (fun i ↦ P.i32 (P.fbInput.tr ((P.fbInput.xco i : W2)))) :=
  paper1_coord_traces_indep_of_cauchy_unique P

/-- A concrete nonzero witness on three-dimensional coordinate vectors.  The coordinate fields
are the standard basis, `q`, trace, and `i32` preserve them, and Cauchy uniqueness follows from
the identity trace alone; the conormal premise remains genuinely independent of that proof. -/
theorem canonicalPaper1CoordTracesIndepReduction_nonempty :
    Nonempty (Paper1CoordTracesIndepReductionInput Unit ℝ
      (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ)
      (Fin 3 → ℝ) (Fin 3 → ℝ)) := by
  let X := Fin 3 → ℝ
  let lap : X →L[ℝ] X := 0
  let tr : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let conormal : X →L[ℝ] X := -(ContinuousLinearMap.id ℝ X)
  let j32 : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let xco : Fin 3 → ↥(LinearMap.ker (lap : X →ₗ[ℝ] X)) :=
    fun i ↦ ⟨Pi.single i 1, by simp [lap]⟩
  let position : Unit → ℝ := fun _ ↦ 1
  let outwardConormal : Unit → ℝ := fun _ ↦ -1
  let scale : Unit → ℝ := fun _ ↦ -1
  let coordinateReading : (Unit → ℝ) →ₗ[ℝ] (Fin 3 → X) :=
    { toFun := fun v i ↦ v () • Pi.single i 1
      map_add' := by
        intro v w
        funext i
        simp [add_smul]
      map_smul' := by
        intro c v
        funext i
        simp [mul_smul] }
  let fbInput : Paper1FBReductionInput Unit ℝ X X X X :=
    { lap := lap
      tr := tr
      conormal := conormal
      j32 := j32
      xco := xco
      position := position
      outwardConormal := outwardConormal
      scale := scale
      position_unit := by intro p; simp [position]
      outwardConormal_unit := by intro p; simp [outwardConormal]
      collinear := by intro p; simp [outwardConormal, scale, position]
      scale_neg := by intro p; simp [scale]
      coordinateReading := coordinateReading
      trace_coordinate_reading := by
        intro i
        simp [coordinateReading, position, j32, tr, xco]
      conormal_coordinate_reading := by
        intro i
        simp [conormal, xco, coordinateReading, outwardConormal] }
  let q : ↥(LinearMap.ker (fbInput.lap : X →ₗ[ℝ] X)) →ₗ[ℝ] X :=
    (LinearMap.ker (fbInput.lap : X →ₗ[ℝ] X)).subtype
  have hbasis : LinearIndependent ℝ (fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) :=
    Pi.linearIndependent_single_one (Fin 3) ℝ
  have hq : LinearIndependent ℝ (fun i ↦ q (fbInput.xco i)) := by
    simpa [q, fbInput, xco] using hbasis
  let i32 : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  refine ⟨{ fbInput := fbInput
            q := q
            q_xco_indep := hq
            i32 := i32
            i32_injective := ?_
            harmonic_boundary_cauchy_unique := ?_ }⟩
  · change Function.Injective (id : X → X)
    exact Function.injective_id
  · intro u huTr huConormal
    change (u : X) = 0 at huTr
    exact Subtype.ext huTr

end CoordinateTraceIndependence

/-! ## 1m. Dirichlet surjectivity from Fredholm duality -/

section DirichletSurjectivity

variable {W2 W0 B32 : Type*}
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [InnerProductSpace ℝ W0] [CompleteSpace W0]
  [NormedAddCommGroup B32] [InnerProductSpace ℝ B32] [CompleteSpace B32]

/-- The exact combined Dirichlet operator, with its product target transported to the equivalent
`L²` product norm so that the Hilbert adjoint is available. -/
def paper1DirichletHilbertOperator (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) :
    W2 →L[ℝ] WithLp 2 (W0 × B32) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ W0 B32).symm :
      (W0 × B32) →L[ℝ] WithLp 2 (W0 × B32)) ∘L
    paper1DirichletOperator lap tr

omit [CompleteSpace W2] [CompleteSpace W0] [CompleteSpace B32] in
@[simp] theorem paper1DirichletHilbertOperator_apply
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) (u : W2) :
    paper1DirichletHilbertOperator lap tr u = WithLp.toLp 2 (lap u, tr u) := rfl

/-- Non-circular reduction data for field 20.  It assumes neither a right inverse nor any
surjectivity, range, cokernel, index, or Dirichlet-kernel dimension statement.  The second field
is the Riesz-represented form of the paper's assertion that a dual annihilator pair must vanish.

The remaining geometric work is substantial: construct the weighted Lockhart--McOwen
parametrix for `(Δ_g, Tr)`; identify the Hilbert adjoint kernel with the manuscript's
`(v,h)` annihilator by weighted duality and boundary transposition; prove its generalized
Dirichlet trace data; obtain the dual-weight Fourier decay on every regular end; and justify the
Green-exhaustion limit and energy argument. -/
structure Paper1DirichletSurjectivityReductionInput (W2 W0 B32 : Type*)
    [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [CompleteSpace W2]
    [NormedAddCommGroup W0] [InnerProductSpace ℝ W0] [CompleteSpace W0]
    [NormedAddCommGroup B32] [InnerProductSpace ℝ B32] [CompleteSpace B32] where
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  dirichlet_fredholm : (paper1DirichletOperator lap tr).IsFredholm
  dual_annihilator_unique : Function.Injective
    (ContinuousLinearMap.adjoint (paper1DirichletHilbertOperator lap tr) :
      WithLp 2 (W0 × B32) → W2)

/-- Fredholm closed range plus uniqueness of the Riesz-represented dual annihilator gives exact
solvability of the weighted Dirichlet problem for every interior and boundary datum. -/
theorem paper1_dirichlet_surjective_of_fredholm_dual_unique
    (P : Paper1DirichletSurjectivityReductionInput W2 W0 B32) :
    ∀ (y : W0) (f : B32), ∃ u : W2, P.lap u = y ∧ P.tr u = f := by
  intro y f
  have hfred : (paper1DirichletHilbertOperator P.lap P.tr).IsFredholm := by
    exact ContinuousLinearMap.isFredholm_equiv_comp.mpr P.dirichlet_fredholm
  obtain ⟨u, hu⟩ :=
    SteklovLean.Index.surjective_of_isFredholm_of_adjoint_injective
      hfred P.dual_annihilator_unique (WithLp.toLp 2 (y, f))
  refine ⟨u, ?_, ?_⟩
  · simpa using congrArg (fun z : WithLp 2 (W0 × B32) => z.fst) hu
  · simpa using congrArg (fun z : WithLp 2 (W0 × B32) => z.snd) hu

/-- Direct Paper 1-shaped consumer.  Its hypotheses contain no reformulation of surjectivity. -/
theorem paper1_dirichlet_surjective_consumer
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32)
    (dirichlet_fredholm : (paper1DirichletOperator lap tr).IsFredholm)
    (dual_annihilator_unique : Function.Injective
      (ContinuousLinearMap.adjoint (paper1DirichletHilbertOperator lap tr) :
        WithLp 2 (W0 × B32) → W2)) :
    ∀ (y : W0) (f : B32), ∃ u : W2, lap u = y ∧ tr u = f :=
  paper1_dirichlet_surjective_of_fredholm_dual_unique
    { lap := lap
      tr := tr
      dirichlet_fredholm := dirichlet_fredholm
      dual_annihilator_unique := dual_annihilator_unique }

/-- A concrete finite-dimensional nonvacuity witness: all three Hilbert spaces are zero.  The
combined zero Dirichlet operator has a zero two-sided parametrix and its adjoint is injective. -/
theorem canonicalPaper1DirichletSurjectivityReduction_nonempty :
    Nonempty (Paper1DirichletSurjectivityReductionInput
      (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0))) := by
  let lap : (EuclideanSpace ℝ (Fin 0)) →L[ℝ] (EuclideanSpace ℝ (Fin 0)) := 0
  let tr : (EuclideanSpace ℝ (Fin 0)) →L[ℝ] (EuclideanSpace ℝ (Fin 0)) := 0
  have hfredHilbert : (paper1DirichletHilbertOperator lap tr).IsFredholm := by
    apply SteklovLean.Atkinson.isFredholm_of_parametrix
      (S := (0 : WithLp 2 ((EuclideanSpace ℝ (Fin 0)) ×
        (EuclideanSpace ℝ (Fin 0))) →L[ℝ] (EuclideanSpace ℝ (Fin 0))))
      (K := 0) (K' := 0)
    · simpa using isCompactOperator_zero
    · simpa using isCompactOperator_zero
    · intro x
      exact Subsingleton.elim _ _
    · intro y
      rw [WithLp.ext_iff]
      apply Prod.ext <;> exact Subsingleton.elim _ _
  have hfred : (paper1DirichletOperator lap tr).IsFredholm :=
    ContinuousLinearMap.isFredholm_equiv_comp.mp hfredHilbert
  refine ⟨{ lap := lap
            tr := tr
            dirichlet_fredholm := hfred
            dual_annihilator_unique := ?_ }⟩
  intro x y _
  rw [WithLp.ext_iff]
  apply Prod.ext <;> exact Subsingleton.elim _ _

end DirichletSurjectivity

/-! ## Tier 1: the 38 analytic inputs -/

/-- **The analytic input of Theorem 6.2 (`paper1_publication.tex:601-615`), field
by field.**

37 fields carrying 38 paper obligations.  Five are realised on concrete carriers and
none is proved for the paper's own surface; each
docstring says so explicitly in its `PACKAGE:` line.  See the module docstring for
the meaning of the type variables and for why bijectivity of the augmented
operator is *not* among the fields.

Only the one-ended case is modelled: `finrank_Adata = 6`, three coordinate
functions, `L_V` valued in `ℝ³`. -/
structure Paper1AnalyticInput
    (H V B32 B12 W2 W0 Adata : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
    [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata] where
  /-- (1) The Laplacian `Δ_g : W^{2,2}_δ(Σ) → W^{0,2}_{δ+2}(Σ)`, bounded
  (`paper:508`; the weighted norm is `paper:250-262`).
  PACKAGE: proved for the concrete invariant weak carrier —
  `Paper1InvariantLaplacianCarrier.invariantWeakPaper1LaplacianFields` chooses
  `W2 = InvariantWeakW22Completion`, `W0 = W02` at the exact shifted weight, and installs the
  completed choice-free intrinsic Hessian trace. Its canonical-representative theorem identifies
  the field literally with the weighted `L²` class of `tr_g (Hess_g u)`, and its diagonal theorem
  fixes the geometer sign as `+∑ᵢ Hess_g u(eᵢ,eᵢ)`. No carrier/operator equality is assumed. This
  is an exact concrete field realization, not an assembly of the other `Paper1AnalyticInput`
  fields for an arbitrary geometric surface. -/
  lap : W2 →L[ℝ] W0
  /-- (2) The trace `Tr : W^{2,2}_δ(Σ) → H^{3/2}(∂Σ)` on the compact collar
  (`paper:513`; the paper's own trace theorem, `paper:302-334`, lands in
  `L²(∂Σ)`, and the `H^{3/2}` refinement is the compact-collar statement quoted at
  `paper:513`).
  PACKAGE: reduction only —
  `SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr` constructs the exact global map
  from an algebraic trace on a dense core and its `W2`-norm estimate, and `tr_restrict` and
  `tr_unique` prove the core formula and uniqueness.  The compact-collar restriction, boundary
  atlas, intrinsic Sobolev identifications, smooth-core density, and geometric core estimate
  remain unproved.  Theorem 4.3 supplies only `W^{1,2}_δ → L²`, not this
  `W^{2,2}_δ → H^{3/2}` input. -/
  tr : W2 →L[ℝ] B32
  /-- (3) The conormal derivative `∂_ν : W^{2,2}_δ(Σ) → H^{1/2}(∂Σ)`
  (`paper:513`, `paper:522`).
  PACKAGE: reduction only —
  `SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal` constructs the exact global
  map from an algebraic dense-core conormal and its `W2`-norm estimate; `conormal_restrict` and
  `conormal_unique` prove the core formula and uniqueness.  The compact-collar restriction,
  boundary atlas, intrinsic Sobolev identifications, smooth-core density, outward unit conormal
  and sign, and geometric core estimate remain unproved.  Theorem 4.3 supplies only
  `W^{1,2}_δ → L²`, not this `W^{2,2}_δ → H^{1/2}` input. -/
  conormal : W2 →L[ℝ] B12
  /-- (4) The inclusion `H^{3/2}(∂Σ) ↪ H^{1/2}(∂Σ)`, needed only to state the
  free-boundary condition `∂_ν x_i = -x_i` in one space (`paper:633-637`).
  PACKAGE: proved for the concrete real Fourier carriers —
  `Paper1ConcreteJ32.concreteFourierPaper1J32Fields` chooses
  `B32 = ConjugateSymmetricFiniteHs κ (3/2)` and
  `B12 = ConjugateSymmetricFiniteHs κ (1/2)`, uses the proved completeness of `B32`, and installs
  the coefficient-preserving continuous inclusion.  Its guarded theorems prove every coefficient
  is unchanged, injectivity, and the exact compatibility square with the concrete `i32`, `emb`,
  and `i12`.  This is not an identification of the intrinsic boundary Sobolev spaces of an
  arbitrary geometric surface with those Fourier carriers, and it does not assemble the other
  fields of `Paper1AnalyticInput`. -/
  j32 : B32 →L[ℝ] B12
  /-- (5) The full asymptotic-data map `q`, defined only on harmonic functions
  (`paper:376` extraction functionals, `paper:422` full data).
  PACKAGE: absent — this is the asymptotic expansion of Lemma 3.4
  (`paper:341-350`), which needs Fourier analysis on the end.  The paper also
  proves continuity of the growing-coefficient extraction at `paper:376-377`;
  this field deliberately does not encode that stronger assertion because
  `Adata` is not topologized. -/
  q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata
  /-- (6) The symplectic form `ω` on asymptotic data (`paper:380-388`).
  PACKAGE: model case only, `SteklovLean.EndAsymptoticData.omega` constructs the exact displayed
  form on a concrete one-end `R³ × R³`.  The cut-flux limit and the geometric data map into
  that space remain absent. -/
  om : BilinForm ℝ Adata
  /-- (7) `ω` is symplectic — alternating and nondegenerate (`paper:390-400`, the
  explicit formula).
  PACKAGE: model case only, `SteklovLean.EndAsymptoticData.omega_isSymplectic`; no identification
  of harmonic asymptotic data with that coefficient model is proved. -/
  om_symplectic : IsSymplectic om
  /-- (8) `dim 𝒜 = 6` (`paper:402-405`).  **One end**: for `L` ends this is `6L`.
  PACKAGE: model case only, `SteklovLean.EndAsymptoticData.finrank_oneEndData`; the quotient of
  harmonic spaces used in the paper is not constructed. -/
  finrank_Adata : finrank ℝ Adata = 6
  /-- (9) The `L²(∂Σ)` boundary pairing between `H^{3/2}` and `H^{1/2}`, i.e.
  `(f, h) ↦ ∫_{∂Σ} f h dS` (`paper:471-478`).
  PACKAGE: reduction only — `BoundaryCircle.paper1BoundaryPairingField` transports the real
  `L²` inner product through the exact `paper1I12Field` and `paper1J32Field` maps. The
  `Paper1Input.paper1_boundary_input_of_fourier_equivalences` bridge installs this pairing along
  with the exact `emb`, `i32`, `i12`, and `j32` maps, while
  `Paper1Input.paper1_boundary_input_of_fourier_equivalences_consumer` exposes those identities.
  The intrinsic boundary parametrisation, measure, and Sobolev/Fourier identifications remain
  unproved, so this is not a geometric boundary-integration theorem. -/
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  /-- The symmetry of the boundary `L²` pairing after both arguments are viewed in
  `H^{1/2}(∂Σ)`.  In the intended boundary Sobolev scale this is commutativity of
  `∫_{∂Σ} f g dS`; it is needed to derive, rather than assume, the normalisation
  functional from Green's identity.
  PACKAGE: reduction only — `BoundaryCircle.paper1BoundaryPairingField_symm` derives symmetry
  from `real_inner_comm` for the transported Fourier pairing, and the boundary bridge installs
  that proof without accepting `bdry_symm` as a hypothesis. -/
  bdry_symm : ∀ f g : B32, bdry f (j32 g) = bdry g (j32 f)
  /-- (10) **Green's identity**
  `ω(u,v) = ⟨Tr u, ∂_ν v⟩ - ⟨Tr v, ∂_ν u⟩` for harmonic `u, v`
  (`paper:469-497`, equation `eq:boundary_pairing_general`).  This is exactly the paper's
  convention `ω(u,v) = -∫(v ∂_νu - u ∂_νv)`; the order of the two boundary terms is
  load-bearing for the identity `L_V(u)_i = ω(u,x_i)`.
  PACKAGE: reduction only, `SteklovLean.GreenExhaustion.green_omega` — from the 23 fields of
  `ExhaustionSetup`; none of those geometric/analytic fields is discharged. -/
  green : ∀ u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)),
      om (q u) (q v)
        = bdry (tr (u : W2)) (conormal (v : W2))
          - bdry (tr (v : W2)) (conormal (u : W2))
  /-- (11) `dim K_D = 3`, where `K_D` is the Dirichlet kernel
  `{u : Δ_g u = 0, Tr u = 0}` (`paper:350`, Lemma 3.4).
  PROVED PACKAGE: `PrincipalCorrectionDataGeometricAssembly.exists_principal_correction_data`
  constructs the genuine one-ended geometric principal/correction package.  The physical
  Dirichlet trace is the same trace used by the proved joint Dirichlet solver, while capped-end
  uniqueness makes the genuine growing reader injective on the joint kernel.  Three corrected
  modes give the reverse dimension inequality; hence the reader is an isomorphism and
  `Paper1FinrankKdirFromPrincipalPartCorrection.finrank_Kdir_of_principalPartCorrectionData`
  gives this exact nested-kernel equality without an index premise. -/
  finrank_Kdir :
    finrank ℝ ↥(LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0)))) = 3
  /-- (12) The extraction map `q` is injective on the Dirichlet kernel
  (`paper:350`, `paper:731`).
  PACKAGE: reduction only — `Paper1Input.paper1_q_inj_Kdir_of_faster_unique` first places a
  zero-data harmonic field in a supplied faster-weight submodule, then applies an independent
  harmonic zero-trace uniqueness theorem on that submodule.  Supporting flat endpoints include
  `FlatEndDataClosure.dataMap_eq_zero_iff`,
  `WeightedTailAssembly.full_tsum_decay_of_fourier_data_zero_from_weightedCircleL2`, and
  `EndDecay.decay_of_data_zero`; they are model results only.  The geometric conformal-end
  transfer, identification of `q`, genuine faster weighted-Sobolev membership and global
  assembly, and removable-singularity or energy uniqueness remain open. -/
  q_inj_Kdir : ∀ u ∈ LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))),
      q u = 0 → u = 0
  /-- (13) The three ambient coordinate functions `x₁, x₂, x₃`, harmonic on `Σ`
  by minimality and lying in `W^{2,2}_δ` for `δ ∈ (-3,-2)`
  (`paper:621-631`, `paper:270-300` for the weight window).
  PACKAGE: proved on the concrete invariant weak carrier —
  `Paper1InvariantCoordinateCarrier.pullbackSemanticTripleToPaper1CoordinateCarrierFields`
  chooses `W2` to be the separated invariant weak completion, `W0` to be the shifted weighted
  `W02`, and `lap` to be the completed intrinsic Hessian trace, then constructs this exact
  dependent field from the actual ambient-coordinate representatives and minimality.  Its
  projection, kernel equation, completion representative, and raw scalar coordinate identity are
  proved without carrier/operator-equality or membership premises.  This is a concrete realization
  of field 13; assembling the other dependent fields into a full `Paper1AnalyticInput` remains
  tracked separately. -/
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  /-- (14) The **free-boundary condition** `∂_ν x_i = -x_i` on `∂Σ`, which is where
  the eigenvalue `-1` comes from (`paper:633-637`).
  PACKAGE: reduction only — `Paper1FBReductionInput` separates the geometric orientation from
  the coordinate Sobolev readings. `oriented_unit_collinear_eq_neg` derives `ν=-x` from unit
  norms, collinearity, and a strictly negative scale; `paper1_fb_of_oriented_unit_collinear`
  transports that vector identity through a linear coordinate-reading map to this exact field.
  The input assumes neither `fb` nor an equivalent coordinate sign identity.  Realising its
  boundary carrier as the actual `∂Σ`, proving free-boundary collinearity and exterior outward
  orientation there, and identifying coordinate readings with the geometric trace and conormal
  maps remain open. -/
  fb : ∀ i, conormal ((xco i : W2)) = -(j32 (tr ((xco i : W2))))
  /-- (15) Proposition 5.13(1) (`paper:429-437`): `q(x₁), q(x₂), q(x₃)` are
  linearly independent.  Uses `a ≠ 0`, i.e. that the end is catenoidal, not planar.
  PACKAGE: reduction only —
  `SteklovLean.CoordinateIndependence.paper1_coordinate_asymptotic_data_independent` projects the
  one-end data to its growing triple `(b₀,a₁,at₁)` and derives this exact independence statement
  from the source-shaped coefficient identities `(0,1,0)`, `(0,0,1)`, and `(a,0,0)`, with
  `a ≠ 0`.  The reduction assumes neither this independence, injectivity of `q`, nor injectivity of
  the growing projection.  Construction of the geometric coordinate functions and data map, and
  proof of those three asymptotic coefficient identities from the regular catenoidal end, remain
  open. -/
  q_xco_indep : LinearIndependent ℝ (fun i ↦ q (xco i))
  /-- (16) Proposition 5.13(2) (`paper:429-440`): `ω(x_i, x_j) = 0`, so the
  coordinate data span an isotropic subspace.
  PACKAGE: reduction only — `paper1_xco_isotropic_of_reduced_input` derives this exact field
  from the reduced Green/free-boundary/boundary-symmetry package, and
  `paper1_xco_isotropic_consumer` exposes the direct field consumer without taking
  `xco_isotropic` as an input. The actual construction of `xco`, `green`, and `fb`, together with
  the intrinsic boundary pairing, remains open or reduced elsewhere; the *consequence* "isotropic
  of half dimension ⟹ Lagrangian" is `isLagrangian_of_isotropic_of_two_mul_finrank` above. -/
  xco_isotropic : ∀ i j, om (q (xco i)) (q (xco j)) = 0
  /-- (17) **Transversality** `q(K_D) ∩ V = 0` (`paper:516`, proved in
  `paper:1471-1495` by the energy identity of the finite-end argument).  This is
  the deepest single input: it is what makes the augmented problem well-posed.
  PACKAGE: reduction only, `SteklovLean.GreenExhaustion.ExhaustionSetup.transverse` — from
  that structure's 23 still-hypothetical exhaustion fields plus field 38.  The existing
  `paper1_transverse` bridge takes a complete `Paper1AnalyticInput`, so it does not itself remove
  this field from the construction interface. -/
  transverse :
    Submodule.map q (LinearMap.ker
        ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))))
      ⊓ Submodule.span ℝ (Set.range fun i ↦ q (xco i)) = ⊥
  /-- (20) **Surjectivity of the unaugmented Dirichlet operator** `(Δ_g, Tr)`
  (`paper:516`, resting on Lemma 3.4, `paper:341-350`).  This replaces the
  bijectivity of the *augmented* operator, which was a field in an earlier draft
  and is now the theorem `aug_bij`.
  PACKAGE: absent. -/
  dirichlet_surjective : ∀ (y : W0) (f : B32), ∃ u : W2, lap u = y ∧ tr u = f
  /-- (21) The embedding `H¹(∂Σ) ↪ L²(∂Σ)` (`paper:607`, Step 2).
  PACKAGE: reduction only — `BoundaryCircle.paper1EmbField` composes the genuine real-carrier
  H¹→H⁰ inclusion with one shared Fourier identification package and has the exact type
  V →L[ℝ] H; `paper1_emb_field_of_fourier_equivalences` is its constructor without a pre-existing
  `emb`. The intrinsic boundary Sobolev/Fourier equivalences and H⁰(∂Σ)=L²(∂Σ) identification
  remain unproved. -/
  emb : V →L[ℝ] H
  /-- (22) **Rellich-Kondrachov on the compact boundary**: `H¹(∂Σ) ↪ L²(∂Σ)` is
  compact (`paper:610`, Step 4).  In the intended model this is the only place
  where compactness of `∂Σ` is used.
  PACKAGE: model case only, `SteklovLean.IntervalSteklov` — where `∂Σ` is two
  points and compactness is finite-dimensionality. -/
  emb_compact : IsCompactOperator (emb : V → H)
  /-- (23) The embedding of field 21 is injective (`H¹` functions are `L²`
  functions) (`paper:607`, Step 2).
  PACKAGE: reduction only — `BoundaryCircle.paper1EmbField_injective` proves injectivity from the
  carrier coefficient identity and the shared equivalences; no injectivity hypothesis is used.
  The actual geometric boundary identification remains unproved. -/
  emb_inj : Function.Injective (emb : V → H)
  /-- (24) The embedding `H^{3/2}(∂Σ) ↪ H¹(∂Σ)` (`paper:607`, Step 2).
  PACKAGE: reduction only — `BoundaryCircle.ConjugateSymmetricFiniteHs` is a genuine real subtype
  of the finite weighted Fourier `Lp` model, not the full complex space. The map
  `BoundaryCircle.conjugateSymmetricFiniteHsInclusion` is coefficient-preserving and
  `BoundaryCircle.conjugateSymmetricFiniteHsInclusion_mem` proves preservation of
  `a(-n)=conj(a(n))`; `BoundaryCircle.paper1I32Field` transports it to the exact field type from
  one shared real Fourier identification package. `canonicalFourierBoundarySobolevEquivalences_exists`
  gives a concrete carrier-choice witness. `Paper1I32ReductionInput` and its direct consumers
  expose the domain/compatibility route without using this interface's `i32` field as an input;
  those compatibility statements remain assumptions, not analytic evidence. Closedness of the
  carrier, intrinsic boundary parametrisation/Sobolev equivalences, and identification of the
  supplied coordinate reading with the geometric Fourier transform remain unproved. -/
  i32 : B32 →L[ℝ] V
  /-- (25) The embedding `H^{1/2}(∂Σ) ↪ L²(∂Σ)` (`paper:522`).
  PACKAGE: absent. -/
  i12 : B12 →L[ℝ] H
  /-- (26) The two routes `H^{3/2} → L²` agree: through `H¹` and through `H^{1/2}`.
  A compatibility of inclusions, with **no paper line**: it is invisible in the
  paper because there all four spaces are subspaces of `L²(∂Σ)` and the two routes
  are literally the same map.  It has to be said here only because `H`, `V`, `B32`
  and `B12` are abstract types.
  PACKAGE: reduction only — `BoundaryCircle.paper1_boundary_sobolev_inclusion_square_commutes`
  proves the equality directly from the four exact maps
  `paper1EmbField`, `paper1I32Field`, `paper1I12Field`, and `paper1J32Field` generated by one
  shared Fourier-equivalence package. `Paper1Input.paper1_i32_input_of_fourier_equivalences`
  installs those maps and discharges compatibility without accepting an `incl_compat` argument;
  `Paper1Input.paper1_i32_incl_compat_consumer_of_fourier_equivalences` exposes the direct
  consumer. The intrinsic boundary Sobolev/Fourier identifications remain unproved. -/
  incl_compat : ∀ f : B32, emb (i32 f) = i12 (j32 f)
  /-- (27) **The `L²`-realisation** of the Steklov operator, as a bounded map
  `H¹(∂Σ) → L²(∂Σ)` (`paper:607`, Step 2).  That such an extension exists is the
  `ΨDO` argument of Proposition 5.23 (`paper:529`); the paper obtains it as the
  closure of the operator first defined on `H^{3/2}`.
  PACKAGE: reduction only — `Paper1Input.Paper1S1ExtensionReductionInput` contains only `i32`,
  its injective dense range, the linear core map, and a norm estimate; its named `S1` is the
  `LinearMap.extendOfNorm` bounded dense extension. `S1_restrict` proves the exact core identity,
  and `S1_unique` proves uniqueness among continuous linear extensions; the direct consumer
  exposes the exact field type without accepting `S1`. The paper-specific `ΨDO` estimate giving
  this H¹-bound for the normalized DtN core map, as well as the geometric core identification,
  remains absent. -/
  S1 : V →L[ℝ] H
  /-- (28) The `L²`-realisation restricts on `H^{3/2}` to `f ↦ ∂_ν u_f`, where
  `u_f` is the normalised harmonic extension (`paper:522` for the definition,
  `paper:607` for the extension).  Stated as: if `u` solves the augmented problem
  with data `(0, f, 0)` then `S₁(i₃₂ f) = i₁₂(∂_ν u)`.
  PACKAGE: reduction only — `Paper1S1CompatReductionInput` omits both `S1` and
  `S1_compat`. Its operator is the bounded dense extension constructed by
  `Paper1S1ExtensionReductionInput.S1`; `paper1_S1_compat_of_core` combines
  `S1_restrict` with only the geometric core identity for normalized harmonic extensions.
  The direct consumer and real zero-map witness are compiled. The geometric core identity,
  construction of normalized harmonic extensions, and the H¹ core bound remain open. -/
  S1_compat : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr ((xco i : W2))) (conormal u + j32 (tr u)) = 0) →
      S1 (i32 f) = i12 (conormal u)
  /-- (29) **Symmetry** of the `L²`-realisation (`paper:585-598`, Proposition 5.25;
  Step 3 is `paper:609`).  In the paper this is Green's identity plus the fact
  that the normalisation makes `ω(u_f, u_g)` vanish.
  PACKAGE: reduction only — `paper1_S1_symm_of_dense_core` extends the core identity from the
  dense range of `i32` to all of `V`, using continuity in both variables. The
  `paper1_S1_symm_consumer` is direct and does not accept `S1_symm` as input. The geometric proof
  that `range i32` is dense and the core Green/normalisation symmetry remain open; this is not a
  geometric proof of either premise. -/
  S1_symm : ∀ u v : V, inner ℝ (emb u) (S1 v) = inner ℝ (S1 u) (emb v)
  /-- (30) The Gårding constant of Corollary 5.21 (`paper:557-563`).
  PACKAGE: reduction only —
  `Paper1CompactCollarLowerBoundInput.C0` defines it as the operator norm `‖R‖` of a supplied
  bounded `L²` remainder in a compact-collar/core decomposition.  No Gårding constant or global
  semiboundedness is accepted as input.  Construction of that decomposition and proof of
  nonnegativity of its principal core term for the geometric Steklov operator remain open. -/
  C0 : ℝ
  /-- (31) **Lower semiboundedness** `⟪S f, f⟫ ≥ -C₀ ‖f‖²` (`paper:557-563`,
  Corollary 5.21, from sharp Gårding).
  PACKAGE: reduction only —
  `Paper1CompactCollarLowerBoundInput.bddBelow` proves this exact global inequality from only the
  dense `H^{3/2}` core, the identity `S₁(i₃₂f)=Sc(f)+R(emb(i₃₂f))`, and nonnegativity of
  `⟨Sc(f),emb(i₃₂f)⟩`.  Cauchy--Schwarz and the operator-norm bound control `R`, and closed-set
  dense induction extends the result to `H¹`.  The direct consumer assumes neither `C0`, this
  inequality, `FormBddBelow`, nor any global semiboundedness statement.  This is a conditional
  compact-collar reduction, not a formalisation of sharp Gårding; its geometric decomposition and
  principal-term nonnegativity remain open. -/
  bddBelow : ∀ u : V, -C0 * ‖emb u‖ ^ 2 ≤ inner ℝ (S1 u) (emb u)
  /-- (32) The real shift `λ` of Step 4 (`paper:610`).
  PACKAGE: reduction only — `canonicalPaper1Shift` defines the shift exactly as `C0 + 1`, and
  `paper1_shift_input_of_C0` installs it without accepting `lam` as an input. This removes only
  the free shift choice; the Gårding constant remains supplied by field 30. -/
  lam : ℝ
  /-- (33) The shift exceeds the Gårding constant, which is what makes `S + λ`
  injective (`paper:610`).
  PACKAGE: reduction only — `canonicalPaper1Shift_gt` proves `C0 < C0 + 1` from `one_pos`, and
  `paper1_shift_input_of_C0` installs `lam_gt` without accepting it as an input. This proves no
  Gårding constant or lower-bound estimate; fields 30 and 31 remain separate. -/
  lam_gt : C0 < lam
  /-- (34) The constant in the elliptic a priori estimate (`paper:607`).
  PACKAGE: reduction only — `canonicalPaper1Cest` is exactly `max ‖S‖ ‖R‖` for a supplied
  left parametrix `S` and remainder `R`, and `paper1_cest_reduction` derives both this constant
  and `APriori A emb Cest` from `S (A x) = x + R (emb x)` using
  `SteklovSetup.apriori_of_parametrix`.  The direct Paper 1 consumer specializes `A` to
  `S1 + lam • emb`; the paper-specific elliptic parametrix remains unconstructed.  This does not
  upgrade field 35, whose parametrix construction is still a separate reduction obligation. -/
  Cest : ℝ
  /-- (35) **The elliptic a priori estimate** `‖f‖_{H¹} ≤ C(‖(S+λ)f‖_{L²} +
  ‖f‖_{L²})` (`paper:607`: "the graph norm is equivalent to the `H¹` norm").
  PACKAGE: reduction only, `SteklovLean.Peetre` + `SteklovLean.Basic` —
  `apriori_of_parametrix` would produce this from a parametrix for `S + λ`, which
  this package does not build; `SteklovLean.Peetre.equivOfEstimate` then consumes
  it, and that is how `sol` below is constructed. -/
  apriori : APriori (S1 + lam • emb) emb Cest
  /-- (36) **Index zero**, in the form "`S + λ` has dense range" (`paper:610`:
  ellipticity gives Fredholm, formal symmetry gives index `0`).
  PACKAGE: reduction only, `SteklovLean.Index.surjective_of_injective_of_isFredholm_of_index_eq_zero`
  now derives this exact statement from the concrete Fredholmness and zero-index claims for the
  operator below.  Neither claim is constructed here. -/
  range_dense : Dense (Set.range ((S1 + lam • emb : V →L[ℝ] H) : V → H))
  /-- (37) `L²(∂Σ)` is infinite dimensional, used only to prove that there are infinitely many
  eigenvalues (`paper:337`).  PACKAGE: proved for the concrete realization
  `BoundaryRealL2.BoundaryL2 κ` when the finite boundary-component type `κ` is nonempty:
  `BoundaryRealL2.boundaryL2_not_finiteDimensional` uses actual real Haar-`L²` cosine modes and
  Mathlib's genuine AddCircle Fourier basis, with no assumed boundary/Fourier equivalence.
  `Paper1BoundaryRealization.infinite_isEigen` is the specialized spectral consumer.  The field
  remains explicit in this generic interface because the claim is false for an arbitrary abstract
  `H`; the concrete theorem does not make such a claim. -/
  H_infinite : ¬ FiniteDimensional ℝ H
  /-- (38) The coordinate boundary traces `x_i|_{∂Σ}` are linearly independent in
  `H¹(∂Σ)` (`paper:505`; its proof is `paper:1473-1476`, inside the finite-end
  transversality argument).
  PACKAGE: reduction only — `Paper1CoordTracesIndepReductionInput` combines the exact field-14
  free-boundary consequence, field-15 independence of `q(x_i)`, injectivity of `i32`, and a
  generic Cauchy uniqueness theorem for every harmonic field with zero trace and zero conormal.
  `paper1_coordinate_traces_linearIndependent` first proves independence in `B32`, and
  `paper1_coord_traces_indep_of_cauchy_unique` transports it to this exact `V`-valued family.
  The input assumes neither trace independence nor `coord_traces_indep`.  Geometric construction
  of `xco`, realization of fields 14 and 15, intrinsic boundary Sobolev identification, and the
  harmonic boundary Cauchy uniqueness theorem remain open. -/
  coord_traces_indep : LinearIndependent ℝ (fun i ↦ i32 (tr ((xco i : W2))))

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Paper1AnalyticInput

/-- A non-circular slice of the Paper 1 data needed to derive coordinate isotropy.  It omits
`xco_isotropic`, `q_xco_indep`, and every unrelated spectral field. -/
structure Paper1XcoIsotropicReductionInput
    (W2 W0 B32 B12 Adata : Type*)
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [AddCommGroup Adata] [Module ℝ Adata] where
  lap : W2 →L[ℝ] W0
  q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata
  om : BilinForm ℝ Adata
  tr : W2 →L[ℝ] B32
  conormal : W2 →L[ℝ] B12
  j32 : B32 →L[ℝ] B12
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  green : ∀ u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)),
      om (q u) (q v)
        = bdry (tr (u : W2)) (conormal (v : W2))
          - bdry (tr (v : W2)) (conormal (u : W2))
  fb : ∀ i, conormal ((xco i : W2)) = -(j32 (tr ((xco i : W2))))
  bdry_symm : ∀ f g : B32, bdry f (j32 g) = bdry g (j32 f)

/-- Coordinate isotropy follows from Green's identity, the free-boundary sign, and boundary
pairing symmetry.  The reduced input deliberately has no `xco_isotropic` field. -/
theorem paper1_xco_isotropic_of_reduced_input
    {W2 W0 B32 B12 Adata : Type*}
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [AddCommGroup Adata] [Module ℝ Adata]
    (P : Paper1XcoIsotropicReductionInput W2 W0 B32 B12 Adata) (i j : Fin 3) :
    P.om (P.q (P.xco i)) (P.q (P.xco j)) = 0 := by
  rw [P.green (P.xco i) (P.xco j), P.fb j, P.fb i]
  rw [map_neg, map_neg, P.bdry_symm (P.tr ((P.xco i : W2))) (P.tr ((P.xco j : W2)))]
  ring

/-- Direct consumer exposing the exact `Paper1AnalyticInput.xco_isotropic` proposition produced by
the non-circular reduced input. -/
theorem paper1_xco_isotropic_consumer
    {W2 W0 B32 B12 Adata : Type*}
    [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [AddCommGroup Adata] [Module ℝ Adata]
    (P : Paper1XcoIsotropicReductionInput W2 W0 B32 B12 Adata) :
    ∀ i j, P.om (P.q (P.xco i)) (P.q (P.xco j)) = 0 := by
  exact paper1_xco_isotropic_of_reduced_input P

namespace Paper1AnalyticInput

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]
  (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)

/-- The paper's boundary normalisation `L_V`, now a definition rather than an
independent assumption.  It is bounded on all of `W²` because it is a finite
tuple of compositions of the supplied continuous trace, conormal, inclusion,
and boundary-pairing maps. -/
def LV : W2 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    -((P.bdry (P.tr ((P.xco i : W2)))).comp
      (P.conormal + P.j32.comp P.tr))

@[simp] theorem LV_apply (u : W2) (i : Fin 3) :
    P.LV u i = -P.bdry (P.tr ((P.xco i : W2)))
      (P.conormal u + P.j32 (P.tr u)) := rfl

/-- On harmonic functions the boundary normalisation is the symplectic pairing
with the coordinate data.  This is the paper's boundary formula, derived from
Green's identity, the free-boundary sign, and the symmetry of the boundary
pairing. -/
theorem LV_eq (u : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) (i : Fin 3) :
    P.LV (u : W2) i = P.om (P.q u) (P.q (P.xco i)) := by
  rw [P.green u (P.xco i), P.fb i]
  change -(P.bdry (P.tr ((P.xco i : W2)))
      (P.conormal (u : W2) + P.j32 (P.tr (u : W2)))) =
    P.bdry (P.tr (u : W2)) (-(P.j32 (P.tr ((P.xco i : W2))))) -
      P.bdry (P.tr ((P.xco i : W2))) (P.conormal (u : W2))
  rw [map_add, map_neg, P.bdry_symm (P.tr ((P.xco i : W2))) (P.tr (u : W2))]
  ring
/-! ## 2. Tier 2: the shifted operator and its resolvent -/

/-- `A = S + λ`, read as a bounded map `H¹(∂Σ) → L²(∂Σ)`. -/
def opA : V →L[ℝ] H := P.S1 + P.lam • P.emb

@[simp] lemma opA_apply (u : V) : P.opA u = P.S1 u + P.lam • P.emb u := rfl

/-- Step 4's injectivity: lower semiboundedness (field 31) plus `λ > C₀`
(field 33). -/
theorem opA_eq_zero {u : V} (hu : P.opA u = 0) : u = 0 := by
  have h1 : inner ℝ (P.S1 u) (P.emb u) + P.lam * ‖P.emb u‖ ^ 2 = 0 := by
    have h : inner ℝ (P.opA u) (P.emb u) = (0 : ℝ) := by rw [hu]; simp
    rw [opA_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    linarith
  have h2 := P.bddBelow u
  have h3 := P.lam_gt
  have h4 : ‖P.emb u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖P.emb u‖]
  have h5 : P.emb u = 0 := by
    have : ‖P.emb u‖ = 0 := by nlinarith [norm_nonneg (P.emb u)]
    exact norm_eq_zero.mp this
  have h6 : (P.emb : V → H) u = (P.emb : V → H) 0 := by simpa using h5
  exact P.emb_inj h6

theorem opA_injective : Function.Injective (P.opA : V → H) := by
  intro u v huv
  have h : P.opA (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have := P.opA_eq_zero h
  exact sub_eq_zero.mp this

/-- The paper's dense-range input for `S + λ` follows from the exact two analytic claims it
uses: Fredholmness and index zero.  This does not establish either claim for the concrete
weighted Dirichlet-to-Neumann operator. -/
theorem range_dense_of_isFredholm_of_index_eq_zero (hfred : P.opA.IsFredholm)
    (hindex : SteklovLean.Index.index P.opA = 0) : Dense (Set.range (P.opA : V → H)) := by
  have hsurj : Function.Surjective (P.opA : V → H) :=
    SteklovLean.Index.surjective_of_injective_of_isFredholm_of_index_eq_zero
      P.opA_injective hfred hindex
  rw [show Set.range (P.opA : V → H) = Set.univ from Set.range_eq_univ.2 hsurj]
  exact dense_univ

/-- `⟪emb u, A v⟫ = ⟪A u, emb v⟫` — Step 3 in the form the resolvent argument
needs. -/
theorem opA_symm (u v : V) : inner ℝ (P.emb u) (P.opA v) = inner ℝ (P.opA u) (P.emb v) := by
  simp only [opA_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [P.S1_symm u v]

/-- The bounded solution operator `(S+λ)⁻¹ : L²(∂Σ) → H¹(∂Σ)`, produced from the a
priori estimate (field 35) by Peetre's lemma. -/
def sol : H →L[ℝ] V :=
  ((equivOfEstimate P.emb_compact P.apriori P.opA_injective P.range_dense).symm : H →L[ℝ] V)

theorem opA_sol (x : H) : P.opA (P.sol x) = x :=
  (equivOfEstimate P.emb_compact P.apriori P.opA_injective P.range_dense).apply_symm_apply x

theorem sol_opA (u : V) : P.sol (P.opA u) = u :=
  P.opA_injective (P.opA_sol (P.opA u))

/-- Symmetry of the resolvent, from symmetry of `S` (field 29). -/
theorem resolvent_symm :
    (LinearMap.comp (P.emb : V →ₗ[ℝ] H) (P.sol : H →ₗ[ℝ] V)).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  calc inner ℝ (P.emb (P.sol x)) y
      = inner ℝ (P.emb (P.sol x)) (P.opA (P.sol y)) := by rw [P.opA_sol y]
    _ = inner ℝ (P.opA (P.sol x)) (P.emb (P.sol y)) := P.opA_symm _ _
    _ = inner ℝ x (P.emb (P.sol y)) := by rw [P.opA_sol x]

/-- **The package's abstract spectral setup, built from the paper's inputs.**
This is `SteklovLean.Basic`'s `SteklovSetup`: it carries the resolvent and nothing
else, and in particular no operator and no domain. -/
def setup : SteklovSetup H V where
  emb := P.emb
  emb_compact := P.emb_compact
  sol := P.sol
  lam := P.lam
  symm := P.resolvent_symm

@[simp] lemma resolvent_apply (x : H) : P.setup.resolvent x = P.emb (P.sol x) := rfl

/-- The resolvent is injective.  `SteklovSetup.finite_eigenvalues_of_le` has to
*assume* this; here it is a theorem. -/
theorem resolvent_injective : Function.Injective (P.setup.resolvent : H → H) := by
  intro x y h
  have h' : P.emb (P.sol x) = P.emb (P.sol y) := h
  have hs : P.sol x = P.sol y := P.emb_inj h'
  calc x = P.opA (P.sol x) := (P.opA_sol x).symm
    _ = P.opA (P.sol y) := by rw [hs]
    _ = y := P.opA_sol y

/-- `H¹(∂Σ)` is dense in `L²(∂Σ)`.  This is **not** a field: it follows from the
resolvent being symmetric and injective, because the range of the resolvent is
contained in the range of the embedding. -/
theorem dense_domain_emb :
    Dense ((LinearMap.range (P.emb : V →ₗ[ℝ] H) : Submodule ℝ H) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have h0 : ∀ x : H, inner ℝ (P.emb (P.sol x)) y = (0 : ℝ) := fun x =>
    (Submodule.mem_orthogonal _ y).mp hy _ ⟨P.sol x, rfl⟩
  have h1 : ∀ x : H, inner ℝ x (P.emb (P.sol y)) = (0 : ℝ) := by
    intro x
    have h := P.resolvent_symm x y
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h
    rw [← h]
    exact h0 x
  have h2 : P.emb (P.sol y) = 0 := inner_self_eq_zero.mp (h1 (P.emb (P.sol y)))
  have h3 : P.setup.resolvent y = P.setup.resolvent 0 := by
    rw [P.resolvent_apply, P.resolvent_apply, h2, map_zero, map_zero]
  exact P.resolvent_injective h3

/-! ## 3. The paper's own notion of eigenvalue, and discreteness -/

/-- The paper's Steklov eigenvalue: `S f = σ f` in the `L²`-realisation with domain
`H¹(∂Σ)`. -/
def IsEigen (σ : ℝ) : Prop := ∃ u : V, u ≠ 0 ∧ P.S1 u = σ • P.emb u

/-- **Corollary 5.21** (`paper:557-563`): every eigenvalue is `≥ -C₀`.  Conditional
on the Gårding field `bddBelow`, which is a hypothesis. -/
theorem eigen_ge {σ : ℝ} (h : P.IsEigen σ) : -P.C0 ≤ σ := by
  obtain ⟨u, hu, heq⟩ := h
  have hembu : P.emb u ≠ 0 := fun hc => hu (P.emb_inj (by simpa using hc))
  have hpos : 0 < ‖P.emb u‖ ^ 2 := by positivity
  have h1 : inner ℝ (P.S1 u) (P.emb u) = σ * ‖P.emb u‖ ^ 2 := by
    rw [heq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h2 := P.bddBelow u
  rw [h1] at h2
  nlinarith

/-- A Steklov eigenvalue is an eigenvalue of the abstract resolvent of
`SteklovLean.Basic`. -/
theorem steklovEigenvalue_of_isEigen {σ : ℝ} (h : P.IsEigen σ) :
    P.setup.steklovEigenvalue σ := by
  obtain ⟨u, hu, heq⟩ := h
  have hne : σ + P.lam ≠ 0 := by
    have hσ : -P.C0 ≤ σ := P.eigen_ge ⟨u, hu, heq⟩
    have := P.lam_gt
    intro hc; linarith
  have hAu : P.opA u = (σ + P.lam) • P.emb u := by rw [opA_apply, heq, ← add_smul]
  have hx : P.opA u ≠ 0 := fun hc => hu (P.opA_eq_zero hc)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := P.opA u) ⟨?_, hx⟩
  rw [Module.End.mem_eigenspace_iff]
  show P.setup.resolvent (P.opA u) = (σ + P.lam)⁻¹ • P.opA u
  rw [P.resolvent_apply, P.sol_opA, hAu, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Step 6, discreteness** (`paper:615`), for the paper's own notion of
eigenvalue: only finitely many Steklov eigenvalues in a bounded interval.  The
engine is `SteklovLean.Basic.finite_hasEigenvalue_of_le`; unlike
`SteklovSetup.finite_eigenvalues_of_le` no injectivity hypothesis is needed here,
because `resolvent_injective` is a theorem. -/
theorem finite_isEigen (M : ℝ) : {σ : ℝ | P.IsEigen σ ∧ |σ| ≤ M}.Finite := by
  refine Set.Finite.subset (P.setup.finite_eigenvalues_of_le P.resolvent_injective M) ?_
  rintro σ ⟨h1, h2⟩
  exact ⟨P.steklovEigenvalue_of_isEigen h1, h2⟩

/-! ## 4. The symplectic bookkeeping of Proposition 5.17 -/

/-- The coordinate subspace `V = span{q(x₁), q(x₂), q(x₃)} ⊂ 𝒜`
(Definition 5.15, `paper:453-457`). -/
def Vcoord : Submodule ℝ Adata := Submodule.span ℝ (Set.range fun i ↦ P.q (P.xco i))

theorem finrank_Vcoord : finrank ℝ P.Vcoord = 3 := by
  rw [Vcoord, finrank_span_eq_card P.q_xco_indep]
  simp

/-- **Proposition 5.13 + Definition 5.15** (`paper:429-457`): the coordinate
subspace is Lagrangian.  Proved from the two fields `q_xco_indep` and
`xco_isotropic` together with `finrank_Adata = 6`; this is where the one-endedness
enters, through `2 * 3 = 6`. -/
theorem isLagrangian_Vcoord : IsLagrangian P.om P.Vcoord := by
  refine isLagrangian_of_isotropic_of_two_mul_finrank P.om_symplectic
    (isIsotropic_span P.om _ P.xco_isotropic) ?_
  rw [P.finrank_Vcoord, P.finrank_Adata]

/-- The Dirichlet kernel `K_D = {u : Δ_g u = 0, Tr u = 0}`, as a subspace of the
harmonic functions (`paper:350`). -/
def Kd : Submodule ℝ ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)) :=
  LinearMap.ker
    ((P.tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)))

/-- **The Dirichlet-kernel data are isotropic** — the paper's "the boundary pairing
makes `q(K)` Lagrangian" (`paper:516`).  Only the isotropy half is proved here, and
it follows from Green's identity (field 10) alone: both traces vanish, so the whole
boundary pairing does.  That `q(K_D)` is *Lagrangian* would additionally need
`dim q(K_D) = 3`, which is `finrank_Kdir` plus injectivity of `q`; it is not needed
below and is not proved. -/
theorem isIsotropic_qKdir : IsIsotropic P.om (Submodule.map P.q P.Kd) := by
  rw [IsIsotropic]
  rintro a ⟨u, hu, rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨v, hv, rfl⟩
  have htu : P.tr ((u : W2)) = 0 := LinearMap.mem_ker.mp hu
  have htv : P.tr ((v : W2)) = 0 := LinearMap.mem_ker.mp hv
  rw [P.green v u, htu, htv]
  simp

/-- `L_V` restricted to the Dirichlet kernel. -/
def LVK : ↥P.Kd →ₗ[ℝ] (Fin 3 → ℝ) :=
  ((P.LV : W2 →ₗ[ℝ] (Fin 3 → ℝ)).comp
    (LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)).subtype).comp P.Kd.subtype

/-- **`L_V|_{K_D}` is injective** — the symplectic heart of Proposition 5.17
(`paper:513`).  Consumes `transverse` (field 17), `q_inj_Kdir` (field 12) and the
Lagrangian property of the coordinate subspace. -/
theorem LVK_injective : Function.Injective (P.LVK) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hLV : P.LV (((v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2)) = 0 := hv
  have h1 : ∀ i, P.om (P.q (P.xco i))
      (P.q (v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0)))) = 0 := by
    intro i
    have hi : P.om (P.q (v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))))
        (P.q (P.xco i)) = 0 := by
      rw [← P.LV_eq _ i, hLV]; rfl
    exact (P.om_symplectic.alt.eq_iff).mp hi
  have h2 : P.q (v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) ∈ P.Vcoord := by
    rw [← P.isLagrangian_Vcoord]
    exact mem_orthogonal_span P.om _ _ h1
  have h3 : P.q (v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) ∈ Submodule.map P.q P.Kd :=
    ⟨_, v.2, rfl⟩
  have hbot := P.transverse
  rw [Submodule.eq_bot_iff] at hbot
  have h4 : P.q (v : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) = 0 := hbot _ ⟨h3, h2⟩
  exact Subtype.ext (P.q_inj_Kdir _ v.2 h4)

theorem finiteDimensional_Kd : FiniteDimensional ℝ ↥P.Kd :=
  FiniteDimensional.of_finrank_pos (by
    have h : finrank ℝ ↥P.Kd = 3 := P.finrank_Kdir
    omega)

/-- `L_V|_{K_D} : K_D ≅ ℝ³`.  Injective by `LVK_injective`, hence bijective because
`dim K_D = 3` (field 11). -/
theorem LVK_bijective : Function.Bijective (P.LVK) := by
  have := P.finiteDimensional_Kd
  refine ⟨P.LVK_injective, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp P.LVK_injective
  have h1 : finrank ℝ ↥P.Kd = 3 := P.finrank_Kdir
  rw [h1]
  simp

/-! ## 5. The augmented operator: a definition and a theorem, not a field -/

/-- The augmented operator `(Δ_g, Tr, L_V)` of Proposition 5.17 (`paper:506-508`).
It is a **definition**, assembled from three fields; in an earlier draft both it
and its bijectivity were fields, which left room for an instance satisfying
bijectivity incompatibly with `lap`, `tr` and `LV`. -/
def aug : W2 →L[ℝ] (W0 × B32 × (Fin 3 → ℝ)) := P.lap.prod (P.tr.prod P.LV)

@[simp] lemma aug_apply (u : W2) : P.aug u = (P.lap u, P.tr u, P.LV u) := rfl

/-- **Proposition 5.17** (`paper:504-514`): the augmented operator is bijective.
This is now a theorem, not a field: given surjectivity of the unaugmented
Dirichlet operator (field 20), everything else is the symplectic bookkeeping of
`LVK_bijective`. -/
theorem aug_bij : Function.Bijective (P.aug : W2 → W0 × B32 × (Fin 3 → ℝ)) := by
  constructor
  · intro u1 u2 h
    have e1 : P.lap u1 = P.lap u2 := congrArg (fun z ↦ z.1) h
    have e2 : P.tr u1 = P.tr u2 := congrArg (fun z ↦ z.2.1) h
    have e3 : P.LV u1 = P.LV u2 := congrArg (fun z ↦ z.2.2) h
    have hw0 : P.lap (u1 - u2) = 0 := by rw [map_sub, e1, sub_self]
    have hwt : P.tr (u1 - u2) = 0 := by rw [map_sub, e2, sub_self]
    have hwl : P.LV (u1 - u2) = 0 := by rw [map_sub, e3, sub_self]
    have hwK : (⟨u1 - u2, hw0⟩ : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) ∈ P.Kd := hwt
    have hz : P.LVK ⟨⟨u1 - u2, hw0⟩, hwK⟩ = P.LVK 0 := by
      show P.LV (u1 - u2) = P.LVK 0
      rw [hwl, map_zero]
    have hker := P.LVK_injective hz
    have hu : u1 - u2 = 0 := by
      have h5 := congrArg (fun z : ↥P.Kd ↦
        ((z : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2)) hker
      simpa using h5
    exact sub_eq_zero.mp hu
  · rintro ⟨y, f, c⟩
    obtain ⟨u, hu1, hu2⟩ := P.dirichlet_surjective y f
    obtain ⟨w, hw⟩ := P.LVK_bijective.2 (P.LV u - c)
    have hlapw : P.lap (((w : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2)) = 0 :=
      LinearMap.mem_ker.mp (w : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))).2
    have htrw : P.tr (((w : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2)) = 0 := w.2
    have hLVw : P.LV (((w : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2))
        = P.LV u - c := hw
    refine ⟨u - ((w : ↥(LinearMap.ker (P.lap : W2 →ₗ[ℝ] W0))) : W2), ?_⟩
    simp only [aug_apply, map_sub, hu1, hu2, hlapw, htrw, hLVw, Prod.mk_sub_mk, sub_zero,
      sub_sub_cancel]

/-- **Step 1** (`paper:604`): the open mapping theorem applied to the augmented
operator. -/
def augEquiv : W2 ≃L[ℝ] (W0 × B32 × (Fin 3 → ℝ)) :=
  ContinuousLinearEquiv.ofBijective P.aug
    (by rw [LinearMap.ker_eq_bot]; exact P.aug_bij.1)
    (by rw [LinearMap.range_eq_top]; exact P.aug_bij.2)

/-- **The normalised harmonic extension** `f ↦ u_f` (`paper:512`).  The inner
composite is `f ↦ (0, f, 0)`. -/
def normExt : B32 →L[ℝ] W2 :=
  ((P.augEquiv.symm : (W0 × B32 × (Fin 3 → ℝ)) →L[ℝ] W2)).comp
    ((ContinuousLinearMap.inr ℝ W0 (B32 × (Fin 3 → ℝ))).comp
      (ContinuousLinearMap.inl ℝ B32 (Fin 3 → ℝ)))

theorem aug_normExt (f : B32) : P.aug (P.normExt f) = (0, f, 0) := by
  show P.augEquiv (P.augEquiv.symm (0, f, 0)) = (0, f, 0)
  exact P.augEquiv.apply_symm_apply _

theorem lap_normExt (f : B32) : P.lap (P.normExt f) = 0 :=
  congrArg (fun z ↦ z.1) (P.aug_normExt f)

theorem tr_normExt (f : B32) : P.tr (P.normExt f) = f :=
  congrArg (fun z ↦ z.2.1) (P.aug_normExt f)

theorem LV_normExt (f : B32) : P.LV (P.normExt f) = 0 :=
  congrArg (fun z ↦ z.2.2) (P.aug_normExt f)

/-- **The Steklov operator** `S f = ∂_ν u_f` on `H^{3/2}(∂Σ)` (`paper:522`). -/
def Sop : B32 →L[ℝ] B12 := P.conormal.comp P.normExt

/-- The `L²`-realisation restricts to `S` on `H^{3/2}` — Step 2's compatibility
(`paper:607`). -/
theorem S1_i32 (f : B32) : P.S1 (P.i32 f) = P.i12 (P.Sop f) :=
  P.S1_compat f (P.normExt f) (P.lap_normExt f) (P.tr_normExt f)
    (fun i ↦ by simpa only [P.LV_apply, Pi.zero_apply] using congrFun (P.LV_normExt f) i)

/-! ## 6. The eigenvalue `-1` -/

/-- `L_V(x_i) = 0`: the coordinate data are isotropic, so the coordinate functions
are already normalised (`paper:637`). -/
theorem LV_xco (i : Fin 3) : P.LV ((P.xco i : W2)) = 0 := by
  funext j
  rw [P.LV_eq (P.xco i) j, P.xco_isotropic i j]
  rfl

/-- `x_i` solves the augmented problem for its own trace (`paper:637`). -/
theorem aug_xco (i : Fin 3) : P.aug ((P.xco i : W2)) = (0, P.tr ((P.xco i : W2)), 0) := by
  have h0 : P.lap ((P.xco i : W2)) = 0 := LinearMap.mem_ker.mp (P.xco i).2
  rw [P.aug_apply, h0, P.LV_xco i]

/-- `S(x_i|∂Σ) = -x_i|∂Σ`: the coordinate functions are eigenfunctions for the
eigenvalue `-1` (Proposition 5.24, `paper:621-637`). -/
theorem S1_xco (i : Fin 3) :
    P.S1 (P.i32 (P.tr ((P.xco i : W2)))) = -(P.emb (P.i32 (P.tr ((P.xco i : W2))))) := by
  rw [P.S1_compat _ ((P.xco i : W2)) (LinearMap.mem_ker.mp (P.xco i).2) rfl
    (fun j ↦ by simpa only [P.LV_apply, Pi.zero_apply] using congrFun (P.LV_xco i) j),
    P.fb i, map_neg, P.incl_compat]

/-- **`-1` is a Steklov eigenvalue** (Proposition 5.24, `paper:621`). -/
theorem isEigen_neg_one : P.IsEigen (-1) := by
  refine ⟨P.i32 (P.tr ((P.xco 0 : W2))), ?_, ?_⟩
  · exact P.coord_traces_indep.ne_zero 0
  · rw [P.S1_xco 0, neg_one_smul]

/-- The eigenvalue `-1` has three independent eigenfunctions.  Nothing here says
its multiplicity is *exactly* three, only that it is at least three; the paper does
not claim more either. -/
theorem exists_three_indep_eigenfunctions_neg_one :
    ∃ f : Fin 3 → V, LinearIndependent ℝ f ∧ ∀ i, P.S1 (f i) = -(P.emb (f i)) :=
  ⟨fun i ↦ P.i32 (P.tr ((P.xco i : W2))), P.coord_traces_indep, fun i ↦ P.S1_xco i⟩

/-! ## 7. The unbounded operator, and Step 5

Everything above is about bounded maps.  Self-adjointness, however, is a statement
about the unbounded operator with its domain, so it needs Mathlib's `LinearPMap`.
The criterion it rests on — a densely defined symmetric operator with a real point
of the resolvent set is self-adjoint — is **not** proved here: it is
`SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint`.  What this section
supplies is the bridge: the operator built from the 38 inputs is an instance of
that file's `SteklovOperator`. -/

/-- The `L²`-realisation of `S` as an unbounded operator on `L²(∂Σ)` with domain
`H¹(∂Σ)`, i.e. the range of `emb`.  (`SteklovLean.Basic` works only with the
resolvent and carries no operator and no domain; `LinearPMap` supplies both, at
the price of the domain bookkeeping in this section.) -/
def steklovPMap : H →ₗ.[ℝ] H where
  domain := LinearMap.range (P.emb : V →ₗ[ℝ] H)
  toFun := (P.S1 : V →ₗ[ℝ] H) ∘ₗ
    ((LinearEquiv.ofInjective (P.emb : V →ₗ[ℝ] H) P.emb_inj).symm : _ →ₗ[ℝ] V)

/-- The inverse of `emb` on the domain of `steklovPMap`. -/
def pre (x : ↥P.steklovPMap.domain) : V :=
  (LinearEquiv.ofInjective (P.emb : V →ₗ[ℝ] H) P.emb_inj).symm x

theorem emb_pre (x : ↥P.steklovPMap.domain) : P.emb (P.pre x) = (x : H) :=
  LinearEquiv.ofInjective_symm_apply (P.emb : V →ₗ[ℝ] H) x

theorem steklovPMap_apply (x : ↥P.steklovPMap.domain) : P.steklovPMap x = P.S1 (P.pre x) := rfl

theorem pre_emb (u : V) (h : P.emb u ∈ P.steklovPMap.domain) : P.pre ⟨P.emb u, h⟩ = u :=
  P.emb_inj (P.emb_pre ⟨P.emb u, h⟩)

theorem steklovPMap_apply_emb (u : V) (h : P.emb u ∈ P.steklovPMap.domain) :
    P.steklovPMap ⟨P.emb u, h⟩ = P.S1 u :=
  congrArg (⇑P.S1) (P.pre_emb u h)

theorem steklovPMap_add_lam (x : ↥P.steklovPMap.domain) :
    P.steklovPMap x + P.lam • (x : H) = P.opA (P.pre x) := by
  rw [P.steklovPMap_apply, opA_apply, P.emb_pre]

theorem steklovPMap_emb_add_lam (u : V) (h : P.emb u ∈ P.steklovPMap.domain) :
    P.steklovPMap ⟨P.emb u, h⟩ + P.lam • P.emb u = P.opA u := by
  rw [opA_apply]
  exact congrArg (fun z ↦ z + P.lam • P.emb u) (P.steklovPMap_apply_emb u h)

/-- **The bridge to `SteklovLean.PMapSpectral`.**  The operator assembled from the
38 inputs, together with the resolvent produced by Peetre's lemma, is an instance
of that file's `SteklovOperator`.  Two of its nine fields are theorems here rather
than hypotheses: `dense_domain` is `dense_domain_emb` and the compactness of the
resolvent is `SteklovSetup.resolvent_isCompactOperator`. -/
def toSteklovOperator : SteklovLean.PMapSpectral.SteklovOperator H where
  S := P.steklovPMap
  dense_domain := P.dense_domain_emb
  symm := by
    intro x y
    show inner ℝ (P.S1 (P.pre x)) ((y : H)) = inner ℝ ((x : H)) (P.S1 (P.pre y))
    rw [← P.emb_pre x, ← P.emb_pre y]
    exact (P.S1_symm (P.pre x) (P.pre y)).symm
  lam := P.lam
  R := P.setup.resolvent
  R_compact := P.setup.resolvent_isCompactOperator
  R_mem := fun x => ⟨P.sol x, rfl⟩
  R_right := fun x =>
    (P.steklovPMap_emb_add_lam (P.sol x) ⟨P.sol x, rfl⟩).trans (P.opA_sol x)
  R_left := fun x => by
    rw [P.steklovPMap_add_lam x]
    show P.emb (P.sol (P.opA (P.pre x))) = (x : H)
    rw [P.sol_opA, P.emb_pre]

/-- The two files' notions of "Steklov eigenvalue" agree, so the imported Step 5 is
a statement about *this* operator. -/
theorem isEigen_iff {σ : ℝ} :
    P.IsEigen σ ↔ P.toSteklovOperator.IsEigenvalue σ := by
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨⟨P.emb u, ⟨u, rfl⟩⟩, ?_, ?_⟩
    · exact fun hc => hu (P.emb_inj (by simpa using hc))
    · exact (P.steklovPMap_apply_emb u _).trans heq
  · rintro ⟨x, hx0, hx⟩
    have hx' : P.S1 (P.pre x) = σ • (x : H) := hx
    refine ⟨P.pre x, ?_, ?_⟩
    · intro hc
      apply hx0
      rw [← P.emb_pre x, hc, map_zero]
    · rw [hx', P.emb_pre x]

/-- **Step 5** (`paper:613`): the `L²`-realisation is self-adjoint.

This is **imported, not proved here**.  The criterion — a densely defined symmetric
operator possessing a bounded, everywhere defined, two-sided inverse at a *real*
point of the resolvent set is self-adjoint — is
`SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint`, proved there from
scratch because Mathlib has no self-adjointness criterion of any kind for a
`LinearPMap`.  All this line does is apply it to `toSteklovOperator`. -/
theorem isSelfAdjoint_steklovPMap : IsSelfAdjoint P.steklovPMap :=
  SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint (D := P.toSteklovOperator)

/-! ## 8. Infinitely many eigenvalues, unbounded above -/

/-- Every nonzero eigenvalue of the resolvent is a Steklov eigenvalue. -/
theorem isEigen_of_hasEigenvalue {mu : ℝ} (hmu : mu ≠ 0)
    (h : Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) mu) :
    P.IsEigen (mu⁻¹ - P.lam) := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hxe : P.setup.resolvent x = mu • x := Module.End.mem_eigenspace_iff.mp hx.1
  have hx0 : x ≠ 0 := hx.2
  have hA : P.opA (P.sol x) = x := P.opA_sol x
  have hemb : P.emb (P.sol x) = mu • x := hxe
  refine ⟨P.sol x, ?_, ?_⟩
  · intro hc
    apply hx0
    rw [← hA, hc, map_zero]
  · have hS : P.S1 (P.sol x) = x - P.lam • P.emb (P.sol x) := by
      refine eq_sub_of_add_eq ?_
      rw [← opA_apply]; exact hA
    have key : (mu⁻¹ - P.lam) • (mu • x) = x - P.lam • (mu • x) := by
      rw [smul_smul, sub_mul, inv_mul_cancel₀ hmu, sub_smul, one_smul, smul_smul]
    rw [hS, hemb, key]

/-- The spectral argument only needs infinite-dimensionality as an explicit
premise.  This factored form lets a concrete boundary realization supply that
premise without projecting the generic field `Paper1AnalyticInput.H_infinite`. -/
theorem infinite_isEigen_of_H_infinite
    (hH : ¬ FiniteDimensional ℝ H) : {σ : ℝ | P.IsEigen σ}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  apply hH
  have hzero : ¬ Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) 0 := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_eq, not_not]
    exact LinearMap.ker_eq_bot.mpr P.resolvent_injective
  have hT : {mu : ℝ |
      Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) mu}.Finite := by
    refine Set.Finite.subset (hfin.image (fun σ ↦ (σ + P.lam)⁻¹)) ?_
    intro mu hmu
    have hmu0 : mu ≠ 0 := fun hc ↦ hzero (hc ▸ hmu)
    refine ⟨mu⁻¹ - P.lam, P.isEigen_of_hasEigenvalue hmu0 hmu, ?_⟩
    field_simp
    ring
  have : Finite {mu : ℝ // Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) mu} :=
    hT.to_subtype
  have hE : (⨆ mu : ℝ, Module.End.eigenspace (P.setup.resolvent : Module.End ℝ H) mu)
      = ⨆ mu : {m : ℝ // Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) m},
          Module.End.eigenspace (P.setup.resolvent : Module.End ℝ H) (mu : ℝ) := by
    refine le_antisymm (iSup_le fun mu ↦ ?_) (iSup_le fun mu ↦ le_iSup _ (mu : ℝ))
    by_cases h : Module.End.HasEigenvalue (P.setup.resolvent : Module.End ℝ H) mu
    · exact le_iSup (fun m : {m : ℝ // Module.End.HasEigenvalue
        (P.setup.resolvent : Module.End ℝ H) m} ↦
        Module.End.eigenspace (P.setup.resolvent : Module.End ℝ H) (m : ℝ)) ⟨mu, h⟩
    · rw [Module.End.hasEigenvalue_iff, not_not] at h
      rw [h]
      exact bot_le
  have hfd : ∀ mu : {m : ℝ // Module.End.HasEigenvalue
      (P.setup.resolvent : Module.End ℝ H) m},
      FiniteDimensional ℝ (Module.End.eigenspace
        (P.setup.resolvent : Module.End ℝ H) (mu : ℝ)) := by
    intro mu
    exact ContinuousLinearMap.finite_dimensional_eigenspace
      P.setup.resolvent_isCompactOperator _ (fun hc ↦ hzero (hc ▸ mu.2))
  have hfdE : FiniteDimensional ℝ
      ↥(⨆ mu : ℝ, Module.End.eigenspace (P.setup.resolvent : Module.End ℝ H) mu) := by
    rw [hE]
    exact Submodule.finiteDimensional_iSup _
  have htop : (⨆ mu : ℝ,
      Module.End.eigenspace (P.setup.resolvent : Module.End ℝ H) mu) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp P.setup.eigenspaces_dense
  have h2 := hfdE
  rw [htop] at h2
  have := h2
  exact (Submodule.topEquiv (R := ℝ) (M := H)).finiteDimensional

/-- **There are infinitely many Steklov eigenvalues.**  Consumes `H_infinite`
(field 37); in the finite-dimensional witness of `SteklovLean.IntervalSteklov` the
statement is false, which is exactly why that field is there. -/
theorem infinite_isEigen : {σ : ℝ | P.IsEigen σ}.Infinite :=
  P.infinite_isEigen_of_H_infinite P.H_infinite

/-- The eigenvalues are unbounded above.  This is **weaker** than the paper's
`σ_n → +∞` (`paper:615`), which is a statement about an enumeration: what is proved
is that no real number is an upper bound.  Bounded below plus discrete plus
infinite gives exactly this much. -/
theorem unbounded_above (M : ℝ) : ∃ σ : ℝ, P.IsEigen σ ∧ M < σ := by
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  refine P.infinite_isEigen (Set.Finite.subset (P.finite_isEigen (max |M| |P.C0|)) ?_)
  intro σ hσ
  have h1 : -P.C0 ≤ σ := P.eigen_ge hσ
  have h2 : σ ≤ M := hc σ hσ
  have hC : P.C0 ≤ max |M| |P.C0| := le_trans (le_abs_self _) (le_max_right _ _)
  have hM : M ≤ max |M| |P.C0| := le_trans (le_abs_self _) (le_max_left _ _)
  exact ⟨hσ, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ## 9. The conditional main theorem -/

/-- **THE CONDITIONAL MAIN THEOREM** (a spectral skeleton for Theorem 6.2,
`paper:601-616`).

All eight conclusions are available from a `Paper1AnalyticInput`; the compiled proof actually
projects 32 of its 37 fields — of which only 25 are load-bearing for the six spectral
conclusions — as itemised in `PAPER1_ALIGNMENT.json` and machine-checked by
`SteklovLean.Paper1DependencyAudit`.
Read it as: *if* the paper's analysis is correct, *then* the discreteness follows
by the deduction formalised here.  It says nothing about whether the analysis is
correct — no complete instance for the paper's surface is constructed in this package.  This is
not a theorem from proper embeddedness, the free-boundary minimal-surface equations, compact
boundary, and one regular catenoidal end.

The second conjunct is imported from `SteklovLean.PMapSpectral`; the other five spectral
conclusions are proved in this file.  The sixth conjunct is the weakened form of `σ_n → +∞`
discussed at `unbounded_above`.  The seventh and eighth conjuncts expose the symplectic structure
of the asymptotic-data space: the form `ω` is symplectic (field 7) and the dimension of `𝒜`
is six (field 8). -/
theorem main_theorem :
    IsCompactOperator (P.setup.resolvent : H → H)
      ∧ IsSelfAdjoint P.steklovPMap
      ∧ (∀ σ : ℝ, P.IsEigen σ → -P.C0 ≤ σ)
      ∧ (∀ M : ℝ, {σ : ℝ | P.IsEigen σ ∧ |σ| ≤ M}.Finite)
      ∧ P.IsEigen (-1)
      ∧ (∀ M : ℝ, ∃ σ : ℝ, P.IsEigen σ ∧ M < σ)
      ∧ IsSymplectic P.om
      ∧ finrank ℝ Adata = 6 :=
  ⟨P.setup.resolvent_isCompactOperator, P.isSelfAdjoint_steklovPMap,
    fun _ h ↦ P.eigen_ge h, P.finite_isEigen, P.isEigen_neg_one, P.unbounded_above,
    P.om_symplectic, P.finrank_Adata⟩

end Paper1AnalyticInput

end SteklovLean.Paper1Input

section AxiomCheck

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr_restrict

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal_restrict

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.tr_unique

/-- info: 'SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1TraceConormalExtensionInput.conormal_unique

/-- info: 'SteklovLean.Paper1Input.paper1_trace_conormal_extension_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_trace_conormal_extension_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1TraceConormalExtension_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1TraceConormalExtension_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1XcoIsotropicReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1XcoIsotropicReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_xco_isotropic_of_reduced_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_xco_isotropic_of_reduced_input

/-- info: 'SteklovLean.Paper1Input.paper1_xco_isotropic_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_xco_isotropic_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1Shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1Shift

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1Shift_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1Shift_gt

/-- info: 'SteklovLean.Paper1Input.paper1_shift_input_of_C0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_shift_input_of_C0

/-- info: 'SteklovLean.Paper1Input.paper1_shift_input_of_C0_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_shift_input_of_C0_consumer

/-- info: 'SteklovLean.Paper1Input.paper1_shift_input_of_C0_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_shift_input_of_C0_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1ParametrixReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1ParametrixReductionInput

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1Cest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1Cest

/-- info: 'SteklovLean.Paper1Input.Paper1CestReductionOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CestReductionOutput

/-- info: 'SteklovLean.Paper1Input.paper1_cest_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_cest_reduction

/-- info: 'SteklovLean.Paper1Input.paper1_cest_reduction_Cest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_cest_reduction_Cest

/-- info: 'SteklovLean.Paper1Input.paper1_parametrix_reduction_input_of_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_parametrix_reduction_input_of_operator

/-- info: 'SteklovLean.Paper1Input.paper1_cest_reduction_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_cest_reduction_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1CestReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1CestReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1S1SymmReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1SymmReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_S1_symm_of_dense_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_S1_symm_of_dense_core

/-- info: 'SteklovLean.Paper1Input.paper1_S1_symm_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_S1_symm_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1S1SymmReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1S1SymmReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput

/-- info: 'SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.C0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.C0

/-- info: 'SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.C0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.C0_nonneg

/-- info: 'SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CompactCollarLowerBoundInput.bddBelow

/-- info: 'SteklovLean.Paper1Input.paper1_C0_bddBelow_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_C0_bddBelow_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1CompactCollarLowerBound_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1CompactCollarLowerBound_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput

/-- info: 'SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1

/-- info: 'SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1_restrict

/-- info: 'SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1ExtensionReductionInput.S1_unique

/-- info: 'SteklovLean.Paper1Input.paper1_S1_extension_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_S1_extension_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1S1ExtensionReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1S1ExtensionReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1S1CompatReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1S1CompatReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_S1_compat_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_S1_compat_of_core

/-- info: 'SteklovLean.Paper1Input.paper1_S1_compat_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_S1_compat_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1S1CompatReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1S1CompatReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.paper1DirichletOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1DirichletOperator

/-- info: 'SteklovLean.Paper1Input.paper1DirichletOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1DirichletOperator_apply

/-- info: 'SteklovLean.Paper1Input.paper1DirichletKernelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1DirichletKernelEquiv

/-- info: 'SteklovLean.Paper1Input.Paper1DirichletIndexReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1DirichletIndexReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_finrank_Kdir_of_dirichlet_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_finrank_Kdir_of_dirichlet_index

/-- info: 'SteklovLean.Paper1Input.paper1_finrank_Kdir_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_finrank_Kdir_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1DirichletIndexReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1DirichletIndexReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1QInjKdirReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1QInjKdirReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_q_inj_Kdir_of_faster_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_q_inj_Kdir_of_faster_unique

/-- info: 'SteklovLean.Paper1Input.paper1_q_inj_Kdir_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_q_inj_Kdir_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1QInjKdirReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1QInjKdirReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.oriented_unit_collinear_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.oriented_unit_collinear_eq_neg

/-- info: 'SteklovLean.Paper1Input.Paper1FBReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1FBReductionInput

/-- info: 'SteklovLean.Paper1Input.Paper1FBReductionInput.outwardConormal_eq_neg_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1FBReductionInput.outwardConormal_eq_neg_position

/-- info: 'SteklovLean.Paper1Input.paper1_fb_of_oriented_unit_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_fb_of_oriented_unit_collinear

/-- info: 'SteklovLean.Paper1Input.paper1_fb_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_fb_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1FBReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1FBReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.Paper1CoordTracesIndepReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1CoordTracesIndepReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_coordinate_traces_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_coordinate_traces_linearIndependent

/-- info: 'SteklovLean.Paper1Input.paper1_coord_traces_indep_of_cauchy_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_coord_traces_indep_of_cauchy_unique

/-- info: 'SteklovLean.Paper1Input.paper1_coord_traces_indep_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_coord_traces_indep_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1CoordTracesIndepReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1CoordTracesIndepReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.paper1DirichletHilbertOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1DirichletHilbertOperator

/-- info: 'SteklovLean.Paper1Input.paper1DirichletHilbertOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1DirichletHilbertOperator_apply

/-- info: 'SteklovLean.Paper1Input.Paper1DirichletSurjectivityReductionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1DirichletSurjectivityReductionInput

/-- info: 'SteklovLean.Paper1Input.paper1_dirichlet_surjective_of_fredholm_dual_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_dirichlet_surjective_of_fredholm_dual_unique

/-- info: 'SteklovLean.Paper1Input.paper1_dirichlet_surjective_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_dirichlet_surjective_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1DirichletSurjectivityReduction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1DirichletSurjectivityReduction_nonempty

/-- info: 'SteklovLean.Paper1Input.transportedLaplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.transportedLaplace

/-- info: 'SteklovLean.Paper1Input.transportedLaplace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.transportedLaplace_apply

/-- info: 'SteklovLean.Paper1Input.norm_transportedLaplace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.norm_transportedLaplace_le

/-- info: 'SteklovLean.Paper1Input.isLagrangian_of_isotropic_of_two_mul_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.isLagrangian_of_isotropic_of_two_mul_finrank

/-- info: 'SteklovLean.Paper1Input.isIsotropic_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.isIsotropic_span

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.LV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.LV

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.LV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.LV_eq

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.range_dense_of_isFredholm_of_index_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.range_dense_of_isFredholm_of_index_eq_zero

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.aug_bij' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.aug_bij

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.LVK_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.LVK_bijective

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.isLagrangian_Vcoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.isLagrangian_Vcoord

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.isIsotropic_qKdir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.isIsotropic_qKdir

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.dense_domain_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.dense_domain_emb

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.S1_i32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.S1_i32

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.isEigen_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.isEigen_neg_one

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.toSteklovOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.toSteklovOperator

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.isEigen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.isEigen_iff

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.isSelfAdjoint_steklovPMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.isSelfAdjoint_steklovPMap

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.finite_isEigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.finite_isEigen

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.infinite_isEigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.infinite_isEigen

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.infinite_isEigen_of_H_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.infinite_isEigen_of_H_infinite

/-- info: 'SteklovLean.Paper1Input.Paper1AnalyticInput.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.Paper1AnalyticInput.main_theorem

end AxiomCheck
