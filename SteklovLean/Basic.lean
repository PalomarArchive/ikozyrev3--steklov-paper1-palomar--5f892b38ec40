module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.

# The discreteness mechanism of the Steklov spectrum on an exterior FBMS

This file formalises the top-level argument of

  I. Kozyrev, *Discreteness of the Steklov Spectrum for Exterior Non-Compact
  Free-Boundary Minimal Surfaces with Regular Ends of Finite Total Curvature*,
  Theorem 6.2 (the Main Theorem).

## Exactly which parts of the proof of Theorem 6.2 are covered

Not all of it.  What this file carries is:

* **Step 4**, in two halves: the factorisation `R = (H¹ ↪ L²) ∘ sol` that makes the
  resolvent compact (`resolvent_isCompactOperator`), and the passage from an a
  priori estimate to a bijective solution operator (`ofEstimate`, via Peetre).
* **the finiteness half of Step 6**: only finitely many eigenvalues in a bounded
  interval (`finite_eigenvalues_of_le`), plus finite multiplicity and completeness
  of the eigenfunctions.  The *other* half of Step 6 — that the lower bound turns
  `|σ_n| → ∞` into `σ_n → +∞` — is NOT formalised.
* **Step 2**'s graph-norm estimate `‖f‖_{H¹} ≤ C(‖(S+lam)f‖_{L²} + ‖f‖_{L²})`,
  which enters as a HYPOTHESIS (`SteklovLean.Peetre.APriori`), not as a theorem.

Step 5 (self-adjointness) is formalised in no form **in this resolver-only file**;
`SteklovLean.PMapSpectral` proves it for an actual `LinearPMap` with a domain.  Steps 1 and 3 are
absorbed into the fields `sol` and `symm` of `SteklovSetup`, i.e. also assumed here.

Separately, and belonging to Sections 5 and 8 of the paper rather than to Theorem
6.2, the section `SymplecticBookkeeping` at the end of this file proves outright
(no hypotheses) the finite-dimensional symplectic linear algebra behind the
Lagrangian normalisation: `IsIsotropic.exists_isLagrangian_isCompl_finrank` and
the dimension count `not_isLagrangian_of_two_ends`.

## What is and is not proved here

Mathlib has no weighted Sobolev spaces on non-compact manifolds, no
Lockhart-McOwen Fredholm theory and no pseudodifferential calculus.  Its theory of
unbounded operators exists but stops far short of what is needed: `LinearPMap`
carries the adjoint (`LinearPMap.adjoint`, notation `T†`), `IsSelfAdjoint`
(`LinearPMap.isSelfAdjoint_def`), symmetry under the name `IsFormalAdjoint` (with
the easy half `T ≤ T†` already proved), `IsClosable` and `closure` — but there is
NO spectrum and no resolvent set for a `LinearPMap`, no enumeration of
eigenvalues, no self-adjointness criterion, and no functional calculus for
unbounded or partial operators (the continuous functional calculus Mathlib does
have is for C\*-algebras).  Only the *spelling* `IsSymmetric` is missing for a
partial map: `LinearMap.IsSymmetric` is stated only for total maps `E →ₗ[𝕜] E`.
Formalising the paper from first principles is therefore out of reach.  What *is*
formalised is the paper's **deduction**: that the discreteness
of the spectrum follows from the analytic facts the paper establishes.  Those facts
enter as the fields of `SteklovSetup` — that is, as *hypotheses*, never as
`axiom`s, so that this file cannot silently become inconsistent and `#print axioms`
below stays at Lean's three core axioms.

That missing API is exactly why the statements below are made about the
**resolvent** `R = (S + lam)⁻¹ : L²(∂Σ) → L²(∂Σ)`, which is bounded and to which
Mathlib's compact-operator spectral theory *does* apply.  This is faithful to the
paper: Step 6 of its proof is precisely the passage from the compactness of `R`
to the spectrum of `S`, and `steklovEigenvalue` below encodes that passage.

## Main results

* `SteklovSetup.resolvent_isCompactOperator` — the resolvent is compact.  This is
  Step 4's factorisation argument: `R` maps `L²` boundedly into `H¹` and `H¹`
  embeds compactly into `L²` (Rellich-Kondrachov on the compact boundary `∂Σ`).
* `SteklovSetup.finiteDimensional_eigenspace` — every Steklov eigenvalue has
  finite multiplicity.
* `SteklovSetup.eigenspaces_dense` — the eigenspaces of the resolvent span a dense
  subspace: the eigenfunctions are a complete system.
* `finite_hasEigenvalue_of_le` — the general fact Mathlib lacks: a compact symmetric
  operator has only finitely many eigenvalues outside any disc about the origin.
* `SteklovSetup.finite_eigenvalues_of_le` — **the discreteness statement**: only
  finitely many Steklov eigenvalues lie in any bounded interval.  Equivalently,
  the eigenvalues can only accumulate at infinity.  Note the hypothesis `hinj`:
  the resolvent must be assumed INJECTIVE.  Without it `0` could be an eigenvalue
  of `R`, and the correspondence `σ ↦ (σ + lam)⁻¹` would not be a correspondence
  (see the remark at `steklovEigenvalue`).
* NOT formalised: `σ_n → +∞`.  That needs the lower bound of Corollary 5.21
  (Gårding), which this package does not carry, and no declaration here supplies
  it.
* `SteklovSetup.ofEstimate` — the setup **built from an a priori estimate** rather
  than from well-posedness.  `SteklovLean.Peetre` (Peetre's lemma) turns
  "estimate + uniqueness + density" into a bounded solution operator, so the
  field `sol` need not be assumed: what is assumed is the Gårding-type estimate
  `‖u‖_{H¹} ≤ C (‖(S+lam) u‖_{L²} + ‖u‖_{L²})`, which is what the paper proves.
  This is the first of the analytic hypotheses to be reduced to something
  smaller; the interior Lockhart-McOwen input is still assumed.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import SteklovLean.Peetre

@[expose] public section

open scoped InnerProductSpace

noncomputable section

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The analytic input of Theorem 6.2, bundled.  Each field is a fact the paper
proves by hand; none of them is assumed here to be provable in Lean.

`H` is `L²(∂Σ)` and `V` is `H¹(∂Σ)`.  `lam` is the real shift for which
`S + lam` is invertible (Step 5 of the paper's proof). -/
structure SteklovSetup (H V : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The inclusion `H¹(∂Σ) ↪ L²(∂Σ)`. -/
  emb : V →L[ℝ] H
  /-- Rellich-Kondrachov on the *compact* boundary `∂Σ`.  This is the only place
  where compactness of `∂Σ` is used, and it is what makes the whole theorem work
  even though `Σ` itself is non-compact. -/
  emb_compact : IsCompactOperator emb
  /-- Well-posedness of the normalised Dirichlet problem together with elliptic
  regularity: the resolvent maps `L²(∂Σ)` boundedly into `H¹(∂Σ)`. -/
  sol : H →L[ℝ] V
  /-- The real shift making `S + lam` invertible. -/
  lam : ℝ
  /-- Symmetry of the Steklov operator (Proposition 6.1), transported to the
  resolvent. -/
  symm : (LinearMap.comp (emb : V →ₗ[ℝ] H) (sol : H →ₗ[ℝ] V)).IsSymmetric

namespace SteklovSetup

variable (D : SteklovSetup H V)

/-- The resolvent `R = (S + lam)⁻¹`, realised as `H¹ ↪ L²` composed with the
solution operator `L² → H¹`. -/
def resolvent : H →L[ℝ] H := D.emb.comp D.sol

@[simp] lemma resolvent_apply (x : H) : D.resolvent x = D.emb (D.sol x) := rfl

lemma coe_resolvent : (D.resolvent : H → H) = (D.emb : V → H) ∘ (D.sol : H → V) :=
  ContinuousLinearMap.coe_comp _ _

/-- **Step 4, factorisation.**  The resolvent is a compact operator: it factors
through the compact embedding `H¹ ↪ L²`.

This is the heart of the paper's strategy.  The Steklov operator itself is
unbounded and non-compact, and `Σ` is non-compact, so no compactness is available
there; but the resolvent lands in `H¹(∂Σ)` and `∂Σ` *is* compact. -/
theorem resolvent_isCompactOperator : IsCompactOperator (D.resolvent : H → H) := by
  rw [coe_resolvent]
  exact D.emb_compact.comp_clm D.sol

lemma resolvent_isSymmetric : (D.resolvent : H →ₗ[ℝ] H).IsSymmetric := D.symm

/-- A real number `σ` is a Steklov eigenvalue when `(σ + lam)⁻¹` is an eigenvalue
of the resolvent.  This is the spectral correspondence of Step 6.

**Trap.**  At `σ = -lam` the expression `(σ + lam)⁻¹` is `0⁻¹`, which in Lean is the
junk value `0`.  So `steklovEigenvalue (-lam)` does not say what it looks like it
says: it degenerates into the assertion `ker R ≠ ⊥`, a statement about the kernel of
the resolvent and not about the Steklov spectrum at all.  The definition is left as
it is — guarding it would complicate every downstream statement — and the danger is
disarmed at the point of use instead: `finiteDimensional_eigenspace` takes
`σ + lam ≠ 0`, and `finite_eigenvalues_of_le` takes `hinj : Injective R`, which rules
out `0` as an eigenvalue of `R` and hence excludes `σ = -lam` outright.  That is why
the injectivity hypothesis is there; it is not a convenience. -/
def steklovEigenvalue (σ : ℝ) : Prop :=
  Module.End.HasEigenvalue (D.resolvent : Module.End ℝ H) (σ + D.lam)⁻¹

/-- **Finite multiplicity.**  Every Steklov eigenvalue has a finite-dimensional
eigenspace. -/
theorem finiteDimensional_eigenspace {σ : ℝ} (h : σ + D.lam ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (D.resolvent : Module.End ℝ H) (σ + D.lam)⁻¹) :=
  ContinuousLinearMap.finite_dimensional_eigenspace D.resolvent_isCompactOperator _
    (inv_ne_zero h)

/-- **Completeness of the eigenfunctions.**  The eigenspaces of the resolvent span
a dense subspace, i.e. the Steklov eigenfunctions form a complete system. -/
theorem eigenspaces_dense :
    (⨆ μ : ℝ, Module.End.eigenspace (D.resolvent : Module.End ℝ H) μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    D.resolvent_isCompactOperator D.resolvent_isSymmetric

/-! ## Building the setup from an a priori estimate

The field `sol` — a bounded solution operator — is well-posedness, and well-posedness is not what
an analyst proves directly: what one proves is an **estimate**, plus uniqueness, plus density of
the range.  `SteklovLean.Peetre` turns the second package into the first, so the setup can be
built from hypotheses much closer to the paper's own.

Note which operator plays the compact one in the estimate: it is the embedding `emb` itself, which
the setup already assumes compact.  So the hypothesis reads

  `‖u‖_{H¹} ≤ C (‖A u‖_{L²} + ‖u‖_{L²})`,

with `A = S + lam`: Gårding's inequality together with elliptic regularity, exactly as in the
paper. -/

open SteklovLean.Peetre in
omit [CompleteSpace H] in
/-- **A parametrix whose remainder factors through the compact embedding IS the estimate.**  This
is the join between the two halves of the package: `SteklovLean.Atkinson` and
`SteklovLean.Perturbation` produce a parametrix `S` with `S A = 1 + (remainder)`, and the
remainder of an elliptic parametrix is smoothing, so it factors through `H¹ ↪ L²` — which is
exactly `R ∘ emb` below.  Feeding the result to `ofEstimate` builds the whole spectral package
out of what the elliptic construction actually delivers.

The constant is `max ‖S‖ ‖R‖`: the parametrix and its remainder set the size of the estimate. -/
theorem apriori_of_parametrix {A : V →L[ℝ] H} (emb : V →L[ℝ] H) (S R : H →L[ℝ] V)
    (hpar : ∀ x, S (A x) = x + R (emb x)) :
    APriori A emb (max ‖S‖ ‖R‖) := by
  intro x
  have hx : x = S (A x) - R (emb x) := by
    rw [hpar x]
    abel
  have h1 : ‖S‖ ≤ max ‖S‖ ‖R‖ := le_max_left _ _
  have h2 : ‖R‖ ≤ max ‖S‖ ‖R‖ := le_max_right _ _
  calc ‖x‖ = ‖S (A x) - R (emb x)‖ := by rw [← hx]
    _ ≤ ‖S (A x)‖ + ‖R (emb x)‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖A x‖ + ‖R‖ * ‖emb x‖ := add_le_add (S.le_opNorm _) (R.le_opNorm _)
    _ ≤ max ‖S‖ ‖R‖ * (‖A x‖ + ‖emb x‖) := by
        nlinarith [norm_nonneg (A x), norm_nonneg (emb x)]

open SteklovLean.Peetre in
/-- **The setup, built from an a priori estimate.**  `A` is `S + lam` read as a bounded map
`H¹(∂Σ) → L²(∂Σ)`; the hypotheses are the estimate, uniqueness, and density of the range. -/
noncomputable def ofEstimate [CompleteSpace V]
    (emb : V →L[ℝ] H) (emb_compact : IsCompactOperator emb)
    {A : V →L[ℝ] H} {C : ℝ} (hest : APriori A emb C)
    (hinj : Function.Injective (A : V → H)) (hdense : Dense (Set.range (A : V → H)))
    (lam : ℝ)
    (symm : (LinearMap.comp (emb : V →ₗ[ℝ] H)
        ((((equivOfEstimate emb_compact hest hinj hdense).symm :
          H →L[ℝ] V) : H →ₗ[ℝ] V))).IsSymmetric) :
    SteklovSetup H V where
  emb := emb
  emb_compact := emb_compact
  sol := ((equivOfEstimate emb_compact hest hinj hdense).symm : H →L[ℝ] V)
  lam := lam
  symm := symm

open SteklovLean.Peetre in
/-- and the solution operator it produces really does solve: `A (sol x) = x` -/
@[simp] theorem ofEstimate_sol [CompleteSpace V]
    (emb : V →L[ℝ] H) (emb_compact : IsCompactOperator emb)
    {A : V →L[ℝ] H} {C : ℝ} (hest : APriori A emb C)
    (hinj : Function.Injective (A : V → H)) (hdense : Dense (Set.range (A : V → H)))
    (lam : ℝ)
    (symm : (LinearMap.comp (emb : V →ₗ[ℝ] H)
        ((((equivOfEstimate emb_compact hest hinj hdense).symm :
          H →L[ℝ] V) : H →ₗ[ℝ] V))).IsSymmetric) (x : H) :
    A ((ofEstimate emb emb_compact hest hinj hdense lam symm).sol x) = x :=
  (equivOfEstimate emb_compact hest hinj hdense).apply_symm_apply x

end SteklovSetup

end


section Discreteness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Eigenvectors of a symmetric operator for distinct eigenvalues are orthogonal. -/
theorem LinearMap.IsSymmetric.inner_eq_zero_of_eigen {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric)
    {μ ν : ℝ} {x y : H} (hx : T x = μ • x) (hy : T y = ν • y) (hμν : μ ≠ ν) :
    inner ℝ x y = 0 := by
  have key : μ * inner ℝ x y = ν * inner ℝ x y := by
    have h := hT x y
    rw [hx, hy] at h
    simpa [real_inner_smul_left, real_inner_smul_right] using h
  have : (μ - ν) * inner ℝ x y = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hμν
  · exact h

omit [CompleteSpace H] in
/-- **The discreteness statement.**  For a compact symmetric operator, only finitely
many eigenvalues lie outside any disc around the origin.

This is the ingredient Mathlib does not provide, and it is what turns "the
resolvent is compact" into "the Steklov eigenvalues accumulate only at infinity".
The proof is the classical one: unit eigenvectors for distinct eigenvalues are
orthogonal, so their images stay uniformly far apart, which no sequence in a
compact set can do. -/
theorem finite_hasEigenvalue_of_le {R : H →L[ℝ] H} (hc : IsCompactOperator (R : H → H))
    (hs : (R : H →ₗ[ℝ] H).IsSymmetric) {ε : ℝ} (hε : 0 < ε) :
    {μ : ℝ | Module.End.HasEigenvalue (R : Module.End ℝ H) μ ∧ ε ≤ |μ|}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  -- An injection `ℕ ↪ S` into the offending set of eigenvalues.
  obtain e := hinf.natEmbedding
  set μ : ℕ → ℝ := fun n => (e n : ℝ) with hμdef
  have hμ_eig : ∀ n, Module.End.HasEigenvalue (R : Module.End ℝ H) (μ n) := fun n => (e n).2.1
  have hμ_big : ∀ n, ε ≤ |μ n| := fun n => (e n).2.2
  have hμ_inj : Function.Injective μ := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  -- Unit eigenvectors.  Obtained by `choose`, so that `x n` stays opaque and the
  -- norm rewrites below cannot unfold it.
  have hunit : ∀ n, ∃ w : H, ‖w‖ = 1 ∧ R w = μ n • w := by
    intro n
    obtain ⟨w, hw⟩ := (hμ_eig n).exists_hasEigenvector
    have hw0 : w ≠ 0 := hw.2
    have hRw : R w = μ n • w := Module.End.mem_eigenspace_iff.mp hw.1
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    · rw [map_smul, hRw, smul_comm]
  choose x hx_norm hx_eig using hunit
  -- Images of distinct unit eigenvectors are `ε`-separated.
  have hsep : ∀ m n, m ≠ n → ε < ‖R (x m) - R (x n)‖ := by
    intro m n hmn
    have hne : μ m ≠ μ n := fun h => hmn (hμ_inj h)
    have horth : inner ℝ (x m) (x n) = (0 : ℝ) :=
      hs.inner_eq_zero_of_eigen (hx_eig m) (hx_eig n) hne
    have hnm : ‖μ m • x m‖ = |μ m| := by
      rw [norm_smul, hx_norm m, mul_one, Real.norm_eq_abs]
    have hnn : ‖μ n • x n‖ = |μ n| := by
      rw [norm_smul, hx_norm n, mul_one, Real.norm_eq_abs]
    have hinner : inner ℝ (μ m • x m) (μ n • x n) = (0 : ℝ) := by
      rw [real_inner_smul_left, real_inner_smul_right, horth]; ring
    have hsq : ‖R (x m) - R (x n)‖ ^ 2 = μ m ^ 2 + μ n ^ 2 := by
      rw [hx_eig m, hx_eig n, norm_sub_sq_real, hinner, hnm, hnn]
      simp [sq_abs]
    have h2 : ε ^ 2 < ‖R (x m) - R (x n)‖ ^ 2 := by
      have hm : ε ^ 2 ≤ μ m ^ 2 := by
        have := hμ_big m; nlinarith [abs_nonneg (μ m), sq_abs (μ m)]
      have hn : ε ^ 2 ≤ μ n ^ 2 := by
        have := hμ_big n; nlinarith [abs_nonneg (μ n), sq_abs (μ n)]
      rw [hsq]; nlinarith
    nlinarith [norm_nonneg (R (x m) - R (x n)), hε]
  -- But the images live in a compact set, so some subsequence is Cauchy.
  have hbdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, hx_norm n]
  have hK : IsCompact (closure ((R : H →ₗ[ℝ] H) '' Set.range x)) :=
    hc.isCompact_closure_image_of_bounded hbdd
  have hmem : ∀ n, R (x n) ∈ closure ((R : H →ₗ[ℝ] H) '' Set.range x) :=
    fun n => subset_closure ⟨x n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨a, -, φ, hφ, hconv⟩ := hK.isSeqCompact hmem
  have hcauchy : CauchySeq (fun n => R (x (φ n))) := hconv.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have h1 := hN (N + 1) (Nat.le_succ N) N le_rfl
  have h2 := hsep (φ (N + 1)) (φ N) (hφ (Nat.lt_succ_self N)).ne'
  rw [dist_eq_norm] at h1
  exact absurd h1 (not_lt.mpr (le_of_lt h2))

end Discreteness

namespace SteklovSetup

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (D : SteklovSetup H V)

/-- **Theorem 6.2, the spectral conclusion.**  Only finitely many Steklov
eigenvalues lie in any bounded interval: the spectrum is discrete and can
accumulate only at infinity.

Together with the lower bound of Corollary 5.21 (Gårding), which the paper proves
separately and which says the spectrum is bounded below, this would give that the
eigenvalues form a sequence tending to `+∞`.  That lower bound is NOT in this
package and that upgrade is NOT formalised anywhere: what is proved here is only
that the eigenvalues can accumulate nowhere but at infinity.

`hinj` is not decoration.  Injectivity of `R` rules out `0` as an eigenvalue of the
resolvent, which is what makes `σ ↦ (σ + lam)⁻¹` a genuine correspondence; without
it `σ = -lam` slips in through Lean's `0⁻¹ = 0` (see `steklovEigenvalue`). -/
theorem finite_eigenvalues_of_le (hinj : Function.Injective D.resolvent) (M : ℝ) :
    {σ : ℝ | D.steklovEigenvalue σ ∧ |σ| ≤ M}.Finite := by
  set C : ℝ := |M| + |D.lam| + 1 with hCdef
  have hCpos : 0 < C := by
    have := abs_nonneg M
    have := abs_nonneg D.lam
    rw [hCdef]; linarith
  have hε : 0 < C⁻¹ := inv_pos.mpr hCpos
  -- An injective operator has no zero eigenvalue.
  have hzero : ¬ Module.End.HasEigenvalue (D.resolvent : Module.End ℝ H) 0 := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_eq, not_not]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hshift : ∀ σ ∈ {σ : ℝ | D.steklovEigenvalue σ ∧ |σ| ≤ M}, σ + D.lam ≠ 0 := by
    intro σ hσ h0
    apply hzero
    have : D.steklovEigenvalue σ := hσ.1
    rwa [steklovEigenvalue, h0, inv_zero] at this
  refine Set.Finite.of_finite_image (f := fun σ : ℝ => (σ + D.lam)⁻¹)
    (Set.Finite.subset
      (finite_hasEigenvalue_of_le D.resolvent_isCompactOperator D.resolvent_isSymmetric hε)
      ?_) ?_
  · -- the image lands among the eigenvalues of modulus at least `C⁻¹`
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨hσ.1, ?_⟩
    have hne : σ + D.lam ≠ 0 := hshift σ hσ
    have hle : |σ + D.lam| ≤ C := by
      have h1 : |σ + D.lam| ≤ |σ| + |D.lam| := abs_add_le _ _
      have h2 : |σ| ≤ |M| := le_trans hσ.2 (le_abs_self M)
      rw [hCdef]; linarith
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.mpr hne) hle
  · -- `σ ↦ (σ + lam)⁻¹` is injective where the shift does not vanish
    intro a ha b hb hab
    have : a + D.lam = b + D.lam := inv_injective hab
    linarith

end SteklovSetup

section NonVacuity

/-! ### The hypotheses are satisfiable

A conditional theorem is worthless if its hypotheses cannot all hold at once: from
contradictory assumptions everything follows.  Hypotheses (unlike `axiom`s) cannot
make the *file* inconsistent, but they can make the theorems vacuous, and that is a
real risk worth discharging.  We do so by exhibiting an instance.

Over `ℝ` itself the identity is a compact operator, because `ℝ` is locally compact,
so `SteklovSetup ℝ ℝ` is inhabited and every theorem above has content. -/

/-- A witness that `SteklovSetup` is satisfiable. -/
noncomputable def trivialSetup : SteklovSetup ℝ ℝ where
  emb := ContinuousLinearMap.id ℝ ℝ
  emb_compact := isCompactOperator_of_locallyCompactSpace_dom _
  sol := ContinuousLinearMap.id ℝ ℝ
  lam := 0
  symm := by
    intro x y
    simp

/-- Consequently the theorems above are not vacuous. -/
theorem steklovSetup_nonempty : Nonempty (SteklovSetup ℝ ℝ) := ⟨trivialSetup⟩

/-! `trivialSetup` shows the hypotheses are satisfiable, but it is a degenerate witness: no
geometry, no Dirichlet problem, and a resolvent that is the identity.  For an honest one see
`SteklovLean.IntervalSteklov`: the Steklov problem of `[0,1]`, where the Dirichlet-to-Neumann map
is *computed* from the harmonic extension and the spectrum comes out `{0, 2}` — the classical
answer — through the machinery above. -/

end NonVacuity

section SymplecticBookkeeping

/-! ### The symplectic bookkeeping of Sections 5 and 8

The asymptotic data of a surface with `L` regular ends form a symplectic vector
space `𝒜` of dimension `6L` (six coefficients per end), in which the image
`q(K_D)` of the Dirichlet kernel is Lagrangian and the coordinate data span an
isotropic subspace `V`.  Choosing a self-adjoint realisation of the Steklov
operator means choosing a Lagrangian complement, so the dimension count is what
decides whether the coordinate functions can be kept.

Nothing here is analysis: it is finite-dimensional symplectic linear algebra, and
therefore is proved outright rather than assumed. -/

open Module (finrank)
open LinearMap (BilinForm)

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  {ω : BilinForm K A} {W V : Submodule K A}

/-- A symplectic form: alternating and nondegenerate. -/
structure IsSymplectic (ω : BilinForm K A) : Prop where
  alt : ω.IsAlt
  nondeg : ω.Nondegenerate

/-- `W` is isotropic when `ω` vanishes on it. -/
def IsIsotropic (ω : BilinForm K A) (W : Submodule K A) : Prop :=
  W ≤ LinearMap.BilinForm.orthogonal ω W

/-- `W` is Lagrangian when it is its own `ω`-orthogonal. -/
def IsLagrangian (ω : BilinForm K A) (W : Submodule K A) : Prop :=
  LinearMap.BilinForm.orthogonal ω W = W

omit [FiniteDimensional K A] in
theorem IsLagrangian.isIsotropic (h : IsLagrangian ω W) : IsIsotropic ω W := by
  rw [IsIsotropic, h]

/-- **A Lagrangian subspace has exactly half the dimension.**  With `dim 𝒜 = 6L`
this is the paper's `dim q(K_D) = 3L`. -/
theorem IsLagrangian.two_mul_finrank (hω : IsSymplectic ω) (hW : IsLagrangian ω W) :
    2 * finrank K W = finrank K A := by
  have h := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg W
  rw [hW] at h
  have hle : finrank K W ≤ finrank K A := Submodule.finrank_le W
  omega

/-- **An isotropic subspace has at most half the dimension.** -/
theorem IsIsotropic.two_mul_finrank_le (hω : IsSymplectic ω) (hV : IsIsotropic ω V) :
    2 * finrank K V ≤ finrank K A := by
  have h := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
  have hmono : finrank K V ≤ finrank K (LinearMap.BilinForm.orthogonal ω V) :=
    Submodule.finrank_mono hV
  have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
  omega

/-- With `L` ends the Lagrangian subspaces have dimension `3L`. -/
theorem IsLagrangian.finrank_ends (hω : IsSymplectic ω) (hW : IsLagrangian ω W)
    {L : ℕ} (hA : finrank K A = 6 * L) : finrank K W = 3 * L := by
  have := hW.two_mul_finrank hω
  omega

/-- **Section 8.4, corrected.**  The coordinate subspace `V` is spanned by the
three coordinate data vectors, so `dim V ≤ 3`, whereas a Lagrangian subspace has
dimension `3L`.  For two or more ends these cannot agree: `V` is isotropic but
*not* Lagrangian.

This is exactly the statement whose subsection heading used to claim the opposite. -/
theorem not_isLagrangian_of_two_ends (hω : IsSymplectic ω) {L : ℕ} (hL : 2 ≤ L)
    (hA : finrank K A = 6 * L) (hV : finrank K V ≤ 3) : ¬ IsLagrangian ω V := by
  intro hlag
  have := hlag.finrank_ends hω hA
  omega

/-- **The dimension side of transversality.**  If the coordinate subspace meets the
Dirichlet-kernel Lagrangian trivially, the two together still fit inside `𝒜`; this
is the room the extension of `V` to a complementary Lagrangian needs. -/
theorem finrank_add_finrank_le_of_disjoint (hVW : V ⊓ W = ⊥) :
    finrank K V + finrank K W ≤ finrank K A := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hVW] at hsup
  simp only [finrank_bot, add_zero] at hsup
  have : finrank K (V ⊔ W : Submodule K A) ≤ finrank K A := Submodule.finrank_le _
  omega

/-- With `L` ends, a coordinate subspace transverse to `q(K_D)` has dimension at
most `3L`; for `L ≥ 1` the paper's `dim V ≤ 3` is consistent with this, and for
`L = 1` the two bounds meet, which is why the one-ended case is special. -/
theorem finrank_le_of_transverse (hω : IsSymplectic ω) (hW : IsLagrangian ω W)
    (hVW : V ⊓ W = ⊥) {L : ℕ} (hA : finrank K A = 6 * L) : finrank K V ≤ 3 * L := by
  have h1 := finrank_add_finrank_le_of_disjoint (K := K) (A := A) hVW
  have h2 := hW.finrank_ends hω hA
  omega

omit [FiniteDimensional K A] in
/-- Isotropy is inherited when a vector `ω`-orthogonal to `V` is adjoined. -/
theorem IsIsotropic.sup_span_singleton (hω : IsSymplectic ω) (hV : IsIsotropic ω V)
    {x : A} (hx : x ∈ LinearMap.BilinForm.orthogonal ω V) :
    IsIsotropic ω (V ⊔ Submodule.span K {x}) := by
  have hVx : ∀ v ∈ V, ω v x = 0 := fun v hv => hx v hv
  have hxV : ∀ v ∈ V, ω x v = 0 := by
    intro v hv
    have := hω.alt.neg_eq x v
    rw [hVx v hv] at this
    simpa using this.symm
  intro a ha
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro b hb
  -- expand both `a` and `b` along `V ⊔ span {x}`
  rw [Submodule.mem_sup] at ha hb
  obtain ⟨v₁, hv₁, y₁, hy₁, rfl⟩ := ha
  obtain ⟨v₂, hv₂, y₂, hy₂, rfl⟩ := hb
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  have h11 : ω v₂ v₁ = 0 := hV hv₁ v₂ hv₂
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h11, hxV v₁ hv₁, hVx v₂ hv₂, hω.alt.self_eq_zero x]
  ring

/-- **Lemma 8.9, existence half.**  Every isotropic subspace of a symplectic space
is contained in a Lagrangian one.

The proof is the standard enlargement argument: while `V` is not yet Lagrangian it
is strictly smaller than its own `ω`-orthogonal, so a vector can be adjoined
keeping isotropy, and the dimension defect drops by two. -/
theorem IsIsotropic.exists_isLagrangian_ge (hω : IsSymplectic ω) :
    ∀ (d : ℕ) (V : Submodule K A), IsIsotropic ω V →
      finrank K A - 2 * finrank K V ≤ d → ∃ L : Submodule K A, IsLagrangian ω L ∧ V ≤ L := by
  intro d
  induction d with
  | zero =>
      intro V hV hd
      refine ⟨V, ?_, le_rfl⟩
      have hdim := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
      have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
      have hhalf : 2 * finrank K V ≤ finrank K A := hV.two_mul_finrank_le hω
      have hfr : finrank K (LinearMap.BilinForm.orthogonal ω V) ≤ finrank K V := by omega
      exact (Submodule.eq_of_le_of_finrank_le hV hfr).symm
  | succ n ih =>
      intro V hV hd
      by_cases hfull : finrank K A ≤ 2 * finrank K V
      · -- already Lagrangian, as in the base case
        refine ⟨V, ?_, le_rfl⟩
        have hdim := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
        have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
        have hfr : finrank K (LinearMap.BilinForm.orthogonal ω V) ≤ finrank K V := by omega
        exact (Submodule.eq_of_le_of_finrank_le hV hfr).symm
      · push Not at hfull
        -- `V` is strictly inside its orthogonal, so there is room to grow
        have hdim := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
        have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
        have hlt : finrank K V < finrank K (LinearMap.BilinForm.orthogonal ω V) := by omega
        obtain ⟨x, hxmem, hxV⟩ :=
          SetLike.exists_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank hV hlt)
        have hViso := hV.sup_span_singleton hω hxmem
        have hgrow : finrank K (V ⊔ Submodule.span K {x} : Submodule K A) = finrank K V + 1 :=
          Submodule.finrank_sup_span_singleton hxV
        obtain ⟨L, hL, hle'⟩ := ih (V ⊔ Submodule.span K {x}) hViso (by omega)
        exact ⟨L, hL, le_trans le_sup_left hle'⟩

/-- Convenient form: every isotropic subspace lies in a Lagrangian one. -/
theorem IsIsotropic.exists_isLagrangian (hω : IsSymplectic ω) (hV : IsIsotropic ω V) :
    ∃ L : Submodule K A, IsLagrangian ω L ∧ V ≤ L :=
  IsIsotropic.exists_isLagrangian_ge hω _ V hV le_rfl

/-- **Corollary 8.10, dimension form.**  A Lagrangian subspace containing the
coordinate data exists, and it has dimension `3L`: the coordinate functions can
always be kept by a self-adjoint realisation, and doing so uses up exactly half of
the asymptotic data. -/
theorem exists_isLagrangian_ge_finrank (hω : IsSymplectic ω) (hV : IsIsotropic ω V)
    {L : ℕ} (hA : finrank K A = 6 * L) :
    ∃ P : Submodule K A, IsLagrangian ω P ∧ V ≤ P ∧ finrank K P = 3 * L := by
  obtain ⟨P, hP, hVP⟩ := hV.exists_isLagrangian hω
  exact ⟨P, hP, hVP, hP.finrank_ends hω hA⟩

omit [FiniteDimensional K A] in
/-- The `ω`-orthogonal of a sum is the intersection of the orthogonals. -/
theorem orthogonal_sup (ω : BilinForm K A) (V W : Submodule K A) :
    LinearMap.BilinForm.orthogonal ω (V ⊔ W)
      = LinearMap.BilinForm.orthogonal ω V ⊓ LinearMap.BilinForm.orthogonal ω W := by
  ext m
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h1, h2⟩ n hn
    rw [Submodule.mem_sup] at hn
    obtain ⟨v, hv, w, hw, rfl⟩ := hn
    simp [h1 v hv, h2 w hw]

/-- **Room to grow while staying transverse.**  If `V` is isotropic, meets the
Lagrangian `W` trivially and is not yet Lagrangian itself, then some vector
`ω`-orthogonal to `V` lies outside `V ⊔ W`.

Were there none, applying `ω`-orthogonality to `V^⊥ ≤ V ⊔ W` would give
`V^⊥ ⊓ W ≤ V`, hence `V^⊥ ⊓ W = ⊥`, and the dimension count would force `V` to be
Lagrangian after all. -/
theorem exists_mem_orthogonal_notMem_sup (hω : IsSymplectic ω) (hW : IsLagrangian ω W)
    (_hV : IsIsotropic ω V) (hVW : V ⊓ W = ⊥) (hlt : 2 * finrank K V < finrank K A) :
    ∃ x ∈ LinearMap.BilinForm.orthogonal ω V, x ∉ V ⊔ W := by
  by_contra hcon
  push Not at hcon
  have hsub : LinearMap.BilinForm.orthogonal ω V ≤ V ⊔ W := hcon
  -- orthogonalising reverses the inclusion
  have h1 : LinearMap.BilinForm.orthogonal ω (V ⊔ W)
      ≤ LinearMap.BilinForm.orthogonal ω (LinearMap.BilinForm.orthogonal ω V) :=
    LinearMap.BilinForm.orthogonal_le hsub
  rw [LinearMap.BilinForm.orthogonal_orthogonal hω.nondeg hω.alt.isRefl,
    orthogonal_sup, hW] at h1
  -- so `V^⊥ ⊓ W` sits inside `V ⊓ W = ⊥`
  have h2 : LinearMap.BilinForm.orthogonal ω V ⊓ W = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← hVW]
    exact le_inf h1 inf_le_right
  -- dimensions then force `V` to be Lagrangian
  have hdimV := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
  have hdimW := hW.two_mul_finrank hω
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.BilinForm.orthogonal ω V) W
  rw [h2] at hsum
  simp only [finrank_bot, add_zero] at hsum
  have hle : finrank K (LinearMap.BilinForm.orthogonal ω V ⊔ W : Submodule K A)
      ≤ finrank K A := Submodule.finrank_le _
  have hVle : finrank K V ≤ finrank K A := Submodule.finrank_le V
  omega

/-- **Lemma 8.9 in full.**  An isotropic subspace transverse to a Lagrangian `W`
extends to a Lagrangian subspace still transverse to `W`. -/
theorem IsIsotropic.exists_isLagrangian_inf_eq_bot_aux (hω : IsSymplectic ω)
    (hW : IsLagrangian ω W) :
    ∀ (d : ℕ) (V : Submodule K A), IsIsotropic ω V → V ⊓ W = ⊥ →
      finrank K A - 2 * finrank K V ≤ d →
      ∃ P : Submodule K A, IsLagrangian ω P ∧ V ≤ P ∧ P ⊓ W = ⊥ := by
  intro d
  induction d with
  | zero =>
      intro V hV hVW hd
      refine ⟨V, ?_, le_rfl, hVW⟩
      have hdim := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
      have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
      have hhalf : 2 * finrank K V ≤ finrank K A := hV.two_mul_finrank_le hω
      have hfr : finrank K (LinearMap.BilinForm.orthogonal ω V) ≤ finrank K V := by omega
      exact (Submodule.eq_of_le_of_finrank_le hV hfr).symm
  | succ n ih =>
      intro V hV hVW hd
      by_cases hfull : finrank K A ≤ 2 * finrank K V
      · refine ⟨V, ?_, le_rfl, hVW⟩
        have hdim := LinearMap.BilinForm.finrank_orthogonal (B := ω) hω.nondeg V
        have hle : finrank K V ≤ finrank K A := Submodule.finrank_le V
        have hfr : finrank K (LinearMap.BilinForm.orthogonal ω V) ≤ finrank K V := by omega
        exact (Submodule.eq_of_le_of_finrank_le hV hfr).symm
      · push Not at hfull
        obtain ⟨x, hxmem, hxnot⟩ := exists_mem_orthogonal_notMem_sup hω hW hV hVW hfull
        have hxV : x ∉ V := fun h => hxnot (Submodule.mem_sup_left h)
        have hViso := hV.sup_span_singleton hω hxmem
        -- transversality survives, because `x` was chosen outside `V ⊔ W`
        have hV'W : (V ⊔ Submodule.span K {x}) ⊓ W = ⊥ := by
          rw [eq_bot_iff]
          intro y hy
          rw [Submodule.mem_inf] at hy
          obtain ⟨hyV', hyW⟩ := hy
          rw [Submodule.mem_sup] at hyV'
          obtain ⟨v, hv, z, hz, rfl⟩ := hyV'
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rcases eq_or_ne c 0 with rfl | hc
          · simp only [zero_smul, add_zero] at hyW ⊢
            rw [← hVW]
            exact ⟨hv, hyW⟩
          · exfalso
            apply hxnot
            have : x = c⁻¹ • ((v + c • x) - v) := by
              rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
            rw [this]
            exact Submodule.smul_mem _ _
              (Submodule.sub_mem _ (Submodule.mem_sup_right hyW) (Submodule.mem_sup_left hv))
        have hgrow : finrank K (V ⊔ Submodule.span K {x} : Submodule K A) = finrank K V + 1 :=
          Submodule.finrank_sup_span_singleton hxV
        obtain ⟨P, hP, hle', hPW⟩ :=
          ih (V ⊔ Submodule.span K {x}) hViso hV'W (by omega)
        exact ⟨P, hP, le_trans le_sup_left hle', hPW⟩

/-- **Lemma 8.9 and Corollary 8.10.**  Given the Lagrangian `W = q(K_D)` of
Dirichlet-kernel data and the isotropic coordinate subspace `V` transverse to it,
there is a Lagrangian `P` containing `V` with `𝒜 = W ⊕ P`.

This is the existence of a coordinate-compatible normalisation: a self-adjoint
realisation of the Steklov operator can always be chosen so that the coordinate
functions remain admissible. -/
theorem IsIsotropic.exists_isLagrangian_isCompl (hω : IsSymplectic ω) (hW : IsLagrangian ω W)
    (hV : IsIsotropic ω V) (hVW : V ⊓ W = ⊥) :
    ∃ P : Submodule K A, IsLagrangian ω P ∧ V ≤ P ∧ IsCompl W P := by
  obtain ⟨P, hP, hVP, hPW⟩ :=
    IsIsotropic.exists_isLagrangian_inf_eq_bot_aux hω hW _ V hV hVW le_rfl
  refine ⟨P, hP, hVP, IsCompl.of_eq ?_ ?_⟩
  · rw [inf_comm]; exact hPW
  · -- both are half-dimensional and meet trivially, so together they fill `𝒜`
    have hdimP := hP.two_mul_finrank hω
    have hdimW := hW.two_mul_finrank hω
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W P
    rw [inf_comm] at hsum
    rw [hPW] at hsum
    simp only [finrank_bot, add_zero] at hsum
    refine Submodule.eq_top_of_finrank_eq ?_
    omega

/-- The complement produced above has the expected dimension `3L`. -/
theorem IsIsotropic.exists_isLagrangian_isCompl_finrank (hω : IsSymplectic ω)
    (hW : IsLagrangian ω W) (hV : IsIsotropic ω V) (hVW : V ⊓ W = ⊥)
    {L : ℕ} (hA : finrank K A = 6 * L) :
    ∃ P : Submodule K A, IsLagrangian ω P ∧ V ≤ P ∧ IsCompl W P ∧ finrank K P = 3 * L := by
  obtain ⟨P, hP, hVP, hcompl⟩ := hV.exists_isLagrangian_isCompl hω hW hVW
  exact ⟨P, hP, hVP, hcompl, hP.finrank_ends hω hA⟩

end SymplecticBookkeeping

section AxiomCheck
/-- info: 'SteklovSetup.resolvent_isCompactOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.resolvent_isCompactOperator
/-- info: 'SteklovSetup.apriori_of_parametrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.apriori_of_parametrix
/-- info: 'SteklovSetup.ofEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.ofEstimate
/-- info: 'SteklovSetup.ofEstimate_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.ofEstimate_sol
/-- info: 'SteklovSetup.finiteDimensional_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.finiteDimensional_eigenspace
/-- info: 'SteklovSetup.eigenspaces_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.eigenspaces_dense
/-- info: 'finite_hasEigenvalue_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_hasEigenvalue_of_le
/-- info: 'SteklovSetup.finite_eigenvalues_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovSetup.finite_eigenvalues_of_le
/-- info: 'steklovSetup_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms steklovSetup_nonempty
/-- info: 'IsLagrangian.two_mul_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsLagrangian.two_mul_finrank
/-- info: 'IsIsotropic.two_mul_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIsotropic.two_mul_finrank_le
/-- info: 'not_isLagrangian_of_two_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isLagrangian_of_two_ends
/-- info: 'finrank_le_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_le_of_transverse
/-- info: 'IsIsotropic.exists_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIsotropic.exists_isLagrangian
/-- info: 'exists_isLagrangian_ge_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isLagrangian_ge_finrank
/-- info: 'exists_mem_orthogonal_notMem_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_mem_orthogonal_notMem_sup
/-- info: 'IsIsotropic.exists_isLagrangian_isCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIsotropic.exists_isLagrangian_isCompl
/-- info: 'IsIsotropic.exists_isLagrangian_isCompl_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIsotropic.exists_isLagrangian_isCompl_finrank
end AxiomCheck
