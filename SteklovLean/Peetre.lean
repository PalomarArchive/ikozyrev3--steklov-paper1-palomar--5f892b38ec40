module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.LocallyConvex.HahnBanach

@[expose] public section

/-!
# Peetre's lemma: an a priori estimate modulo a compact operator

This is the abstract engine of every elliptic Fredholm theorem, Lockhart–McOwen's included.  In
that theory one proves, by hand, an estimate of the shape

  `‖u‖_{k+m,δ} ≤ C (‖A u‖_{k,δ} + ‖u‖_{L²(K)})`

on a non-compact manifold — an elliptic estimate on the interior glued to model estimates on the
ends — and then *deduces* that `A` is semi-Fredholm.  The deduction is what lives here, and it is
pure functional analysis: no manifold, no operator of any particular shape.

`Basic.lean` currently takes the *conclusion* of that analysis as a hypothesis (the field `sol`,
"the resolvent maps `L²` boundedly into `H¹`", i.e. well-posedness).  With this file the
hypothesis can be weakened to what an analyst actually proves — an estimate, uniqueness, and
density — see `equivOfEstimate`.

## Main results

* `APriori` — the estimate, as a predicate.
* `finiteDimensional_ker` — the kernel is finite-dimensional.  (Riesz' theorem applied to the
  unit ball of the kernel, which the estimate makes compact.)
* `exists_bound_of_disjoint` — on any closed subspace meeting the kernel trivially the estimate
  improves to `‖x‖ ≤ C' ‖T x‖`: the compact term can be absorbed.
* `isClosed_range` — hence the range is closed.
* `equivOfEstimate` — estimate + injectivity + dense range ⟹ `T` is a linear homeomorphism, so
  its inverse is bounded.  This is the form in which well-posedness is usually obtained.
-/

open Metric Filter Set
open scoped Topology

noncomputable section

namespace SteklovLean.Peetre

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The a priori estimate.**  `‖x‖ ≤ C (‖T x‖ + ‖K x‖)`, with `K` destined to be compact: the
second term is the "lower order" or "local" term that the estimate does not control. -/
def APriori (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (C : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)

variable {T : X →L[ℝ] Y} {K : X →L[ℝ] Z} {C : ℝ}

omit [CompleteSpace X] in
/-- An a priori estimate on a dense subset extends to the whole normed
space because both sides are continuous. -/
theorem apriori_of_dense_set {S : Set X} (hS : Dense S)
    (h : ∀ x ∈ S, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) : APriori T K C := by
  intro x
  let A : Set X := {y | ‖y‖ ≤ C * (‖T y‖ + ‖K y‖)}
  have hAclosed : IsClosed A := by
    exact isClosed_le continuous_norm
      (continuous_const.mul (T.continuous.norm.add K.continuous.norm))
  have hSA : S ⊆ A := by
    intro y hy
    exact h y hy
  have hx : x ∈ closure S := by
    rw [hS.closure_eq]
    exact mem_univ x
  exact hAclosed.closure_subset_iff.mpr hSA hx

omit [CompleteSpace X] in
/-- A quadratic Peetre estimate on a dense subset extends to the whole
space.  This is the form produced directly by elliptic energy estimates. -/
theorem apriori_of_dense_set_sq {S : Set X} (hS : Dense S) (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ‖x‖ ^ 2 ≤ C * (‖T x‖ ^ 2 + ‖K x‖ ^ 2)) :
    APriori T K (Real.sqrt C) := by
  apply apriori_of_dense_set hS
  intro x hx
  apply (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg (Real.sqrt_nonneg C) (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mp
  calc
    ‖x‖ ^ 2 ≤ C * (‖T x‖ ^ 2 + ‖K x‖ ^ 2) := h x hx
    _ ≤ C * (‖T x‖ + ‖K x‖) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith [norm_nonneg (T x), norm_nonneg (K x)]
    _ = (Real.sqrt C * (‖T x‖ + ‖K x‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]

omit [CompleteSpace X] in
/-- on the kernel the estimate says the compact operator is bounded below -/
theorem norm_le_of_mem_ker (hest : APriori T K C) {x : X} (hx : T x = 0) :
    ‖x‖ ≤ C * ‖K x‖ := by
  have h := hest x
  rw [hx, norm_zero, zero_add] at h
  exact h

/-- **Peetre, first half: the kernel is finite-dimensional.**  The estimate makes the identity of
the kernel factor through a compact operator, so the unit ball of the kernel is compact and
Riesz' theorem applies. -/
theorem finiteDimensional_ker (hK : IsCompactOperator K) (hest : APriori T K C) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) := by
  set N := LinearMap.ker (T : X →ₗ[ℝ] Y) with hN
  have hclosed : IsClosed (N : Set X) := T.isClosed_ker
  have : CompleteSpace N := hclosed.completeSpace_coe
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ (r := 1) one_pos ?_
  -- the compact set the images live in
  have hSc : IsCompact (closure (K '' closedBall (0 : X) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  refine IsSeqCompact.isCompact ?_
  intro u hu
  -- the images lie in a compact set, so a subsequence of them converges
  have hmem : ∀ n, K ((u n : X)) ∈ closure (K '' closedBall (0 : X) 1) := by
    intro n
    refine subset_closure ⟨(u n : X), ?_, rfl⟩
    have := hu n
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]
    exact this
  obtain ⟨z, -, φ, hφ, hlim⟩ := hSc.isSeqCompact hmem
  -- the estimate turns that into a Cauchy sequence upstairs
  have hCauchy : CauchySeq (fun n ↦ u (φ n)) := by
    have himg : CauchySeq (fun n ↦ K ((u (φ n) : X))) := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at himg ⊢
    intro ε hε
    by_cases hC : 0 < C
    · obtain ⟨N₀, hN₀⟩ := himg (ε / C) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hkm : T ((u (φ m) : X)) = 0 := (u (φ m)).2
      have hkn : T ((u (φ n) : X)) = 0 := (u (φ n)).2
      have hker : T ((u (φ m) : X) - (u (φ n) : X)) = 0 := by
        rw [map_sub, hkm, hkn, sub_zero]
      have h1 := norm_le_of_mem_ker hest hker
      have h2 : ‖K ((u (φ m) : X) - (u (φ n) : X))‖ < ε / C := by
        rw [map_sub, ← dist_eq_norm]
        exact hN₀ m hm n hn
      calc dist (u (φ m)) (u (φ n)) = ‖(u (φ m) : X) - (u (φ n) : X)‖ := by
            rw [Subtype.dist_eq, dist_eq_norm]
        _ ≤ C * ‖K ((u (φ m) : X) - (u (φ n) : X))‖ := h1
        _ < C * (ε / C) := by exact mul_lt_mul_of_pos_left h2 hC
        _ = ε := by field_simp
    · -- a nonpositive constant forces every difference to vanish
      push Not at hC
      refine ⟨0, fun m _ n _ ↦ ?_⟩
      have hkm : T ((u (φ m) : X)) = 0 := (u (φ m)).2
      have hkn : T ((u (φ n) : X)) = 0 := (u (φ n)).2
      have hker : T ((u (φ m) : X) - (u (φ n) : X)) = 0 := by
        rw [map_sub, hkm, hkn, sub_zero]
      have h1 := norm_le_of_mem_ker hest hker
      have h2 : C * ‖K ((u (φ m) : X) - (u (φ n) : X))‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _)
      have h3 : ‖(u (φ m) : X) - (u (φ n) : X)‖ = 0 := le_antisymm (h1.trans h2) (norm_nonneg _)
      have hd : dist (u (φ m)) (u (φ n)) = 0 := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact h3
      rw [hd]
      exact hε
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨x, ?_, φ, hφ, hx⟩
  -- the limit is still in the closed ball
  have hball : IsClosed (closedBall (0 : N) 1) := isClosed_closedBall
  exact hball.mem_of_tendsto hx (Eventually.of_forall (fun n ↦ hu (φ n)))

/-! ## The compact term is absorbed away from the kernel -/

/-- **Peetre, second half.**  On a closed subspace meeting the kernel trivially the compact term
of the estimate can be absorbed: the estimate becomes `‖x‖ ≤ C' ‖T x‖`.  This is the step that
turns an a priori estimate into a closed range. -/
theorem exists_bound_of_disjoint (hK : IsCompactOperator K) (hest : APriori T K C)
    {W : Submodule ℝ X} (hWclosed : IsClosed (W : Set X))
    (hdisj : ∀ x ∈ W, T x = 0 → x = 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ x ∈ W, ‖x‖ ≤ C' * ‖T x‖ := by
  by_cases hC : 0 < C
  swap
  · -- a nonpositive constant makes the whole space trivial, and the claim is vacuous
    push Not at hC
    refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    have h1 : ‖x‖ ≤ 0 :=
      le_trans (hest x) (mul_nonpos_of_nonpos_of_nonneg hC (by positivity))
    have h2 : ‖x‖ = 0 := le_antisymm h1 (norm_nonneg _)
    rw [h2, one_mul]
    exact norm_nonneg _
  by_contra hcon
  push Not at hcon
  -- a sequence of unit vectors in `W` on which `T` is arbitrarily small
  have hstep : ∀ n : ℕ, ∃ x, x ∈ W ∧ ((n : ℝ) + 1) * ‖T x‖ < ‖x‖ := by
    intro n
    obtain ⟨x, hxW, hx⟩ := hcon ((n : ℝ) + 1) (by positivity)
    exact ⟨x, hxW, hx⟩
  choose f hfW hf using hstep
  have hfne : ∀ n, ‖f n‖ ≠ 0 := by
    intro n h0
    have h := hf n
    rw [h0] at h
    have hx : f n = 0 := norm_eq_zero.1 h0
    rw [hx] at h
    simp at h
  have hfpos : ∀ n, 0 < ‖f n‖ := fun n ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hfne n))
  set u : ℕ → X := fun n ↦ ‖f n‖⁻¹ • f n with hudef
  have hunorm : ∀ n, ‖u n‖ = 1 := by
    intro n
    rw [hudef]
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f n))]
    exact inv_mul_cancel₀ (hfne n)
  have huW : ∀ n, u n ∈ W := fun n ↦ W.smul_mem _ (hfW n)
  have huT : ∀ n : ℕ, ‖T (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos := hfpos n
    have h := hf n
    have h1 : ‖T (u n)‖ = ‖f n‖⁻¹ * ‖T (f n)‖ := by
      rw [hudef]
      simp only [map_smul, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg (f n))]
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    rw [h1, le_div_iff₀ hn1]
    calc ‖f n‖⁻¹ * ‖T (f n)‖ * ((n : ℝ) + 1)
        = ‖f n‖⁻¹ * (((n : ℝ) + 1) * ‖T (f n)‖) := by ring
      _ ≤ ‖f n‖⁻¹ * ‖f n‖ := mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity)
      _ = 1 := inv_mul_cancel₀ (hfne n)
  -- the images have a convergent subsequence
  have hSc : IsCompact (closure (K '' closedBall (0 : X) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, K (u n) ∈ closure (K '' closedBall (0 : X) 1) := by
    intro n
    refine subset_closure ⟨u n, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right, hunorm n]
  obtain ⟨z, -, φ, hφ, hlim⟩ := hSc.isSeqCompact hmem
  -- so the sequence itself is Cauchy: the `T` term is small and the `K` term is Cauchy
  have hTzero : Tendsto (fun n ↦ ‖T (u (φ n))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ huT (φ n)) ?_
    have hcomp : Tendsto ((fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ φ) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact hcomp
  have hCauchy : CauchySeq (fun n ↦ u (φ n)) := by
    have himg : CauchySeq (fun n ↦ K (u (φ n))) := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at himg ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := himg (ε / (3 * C)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hTzero) (ε / (3 * C)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm₁ : m ≥ N₁ := le_trans (le_max_left _ _) hm
    have hm₂ : m ≥ N₂ := le_trans (le_max_right _ _) hm
    have hn₁ : n ≥ N₁ := le_trans (le_max_left _ _) hn
    have hn₂ : n ≥ N₂ := le_trans (le_max_right _ _) hn
    have hTm : ‖T (u (φ m))‖ < ε / (3 * C) := by
      have := hN₂ m hm₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hTn : ‖T (u (φ n))‖ < ε / (3 * C) := by
      have := hN₂ n hn₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hKmn : ‖K (u (φ m)) - K (u (φ n))‖ < ε / (3 * C) := by
      have := hN₁ m hm₁ n hn₁
      rwa [dist_eq_norm] at this
    have hTmn : ‖T (u (φ m) - u (φ n))‖ ≤ ‖T (u (φ m))‖ + ‖T (u (φ n))‖ := by
      rw [map_sub]
      exact norm_sub_le _ _
    have hKmn' : ‖K (u (φ m) - u (φ n))‖ < ε / (3 * C) := by
      rw [map_sub]
      exact hKmn
    have hkey := hest (u (φ m) - u (φ n))
    rw [dist_eq_norm]
    calc ‖u (φ m) - u (φ n)‖
        ≤ C * (‖T (u (φ m) - u (φ n))‖ + ‖K (u (φ m) - u (φ n))‖) := hkey
      _ < C * (3 * (ε / (3 * C))) := by
          refine (mul_lt_mul_of_pos_left ?_ hC)
          have := hTmn
          linarith
      _ = ε := by field_simp
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  -- the limit is a unit vector of `W` in the kernel: impossible
  have hwW : w ∈ W := hWclosed.mem_of_tendsto hw (Eventually.of_forall (fun n ↦ huW (φ n)))
  have hwnorm : ‖w‖ = 1 := by
    have : Tendsto (fun n ↦ ‖u (φ n)‖) atTop (𝓝 ‖w‖) := (continuous_norm.tendsto w).comp hw
    have hconst : Tendsto (fun n : ℕ ↦ ‖u (φ n)‖) atTop (𝓝 1) := by
      simp only [hunorm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique this hconst
  have hwT : T w = 0 := by
    have h1 : Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 (T w)) := (T.continuous.tendsto w).comp hw
    have h2 : Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hTzero
    exact tendsto_nhds_unique h1 h2
  have := hdisj w hwW hwT
  rw [this, norm_zero] at hwnorm
  exact absurd hwnorm (by norm_num)

/-! ## Closed range, and well-posedness -/

/-- **Peetre's conclusion: the range is closed.**  Together with `finiteDimensional_ker` this is
semi-Fredholmness — the half of a Fredholm theorem that an a priori estimate alone can give. -/
theorem isClosed_range (hK : IsCompactOperator K) (hest : APriori T K C) :
    IsClosed (Set.range (T : X → Y)) := by
  have hfin := finiteDimensional_ker hK hest
  obtain ⟨P, hP⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker (T : X →ₗ[ℝ] Y))
  set W := LinearMap.ker (P : X →ₗ[ℝ] LinearMap.ker (T : X →ₗ[ℝ] Y)) with hW
  have hWclosed : IsClosed (W : Set X) := P.isClosed_ker
  have hdisj : ∀ x ∈ W, T x = 0 → x = 0 := by
    intro x hxW hxT
    have hxN : x ∈ LinearMap.ker (T : X →ₗ[ℝ] Y) := hxT
    have h1 : P x = (⟨x, hxN⟩ : LinearMap.ker (T : X →ₗ[ℝ] Y)) := hP ⟨x, hxN⟩
    have h2 : P x = 0 := hxW
    rw [h1] at h2
    exact congrArg Subtype.val h2
  obtain ⟨C', hC'pos, hbound⟩ := exists_bound_of_disjoint hK hest hWclosed hdisj
  have hWcomplete : CompleteSpace W := hWclosed.completeSpace_coe
  set TW : W →L[ℝ] Y := T.comp W.subtypeL with hTW
  have hanti : AntilipschitzWith (Real.toNNReal C') TW := by
    refine ContinuousLinearMap.antilipschitz_of_bound TW (fun x ↦ ?_)
    have h := hbound (x : X) x.2
    have hcoe : (Real.toNNReal C' : ℝ) = C' := Real.coe_toNNReal C' hC'pos.le
    rw [hcoe]
    exact h
  have hclosed : IsClosed (Set.range (TW : W → Y)) :=
    hanti.isClosed_range TW.uniformContinuous
  have hrange : Set.range (TW : W → Y) = Set.range (T : X → Y) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(w : X), rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x - ((P x : X)), ?_⟩, ?_⟩
      · show P (x - ((P x : X))) = 0
        rw [map_sub]
        have hfix : P ((P x : X)) = P x := hP (P x)
        rw [hfix, sub_self]
      · show T (x - ((P x : X))) = T x
        rw [map_sub]
        have hker : T ((P x : X)) = 0 := (P x).2
        rw [hker, sub_zero]
  rw [← hrange]
  exact hclosed

/-- **Well-posedness from an estimate.**  An a priori estimate, uniqueness and density give a
bounded solution operator.  This is the shape in which such a statement is actually proved in
elliptic theory — and the field `sol` of `SteklovSetup` is exactly such a solution operator. -/
theorem bijective_of_estimate [CompleteSpace Y] (hK : IsCompactOperator K) (hest : APriori T K C)
    (hinj : Function.Injective (T : X → Y)) (hdense : Dense (Set.range (T : X → Y))) :
    Function.Bijective (T : X → Y) := by
  refine ⟨hinj, ?_⟩
  have hclosed := isClosed_range hK hest
  have huniv : Set.range (T : X → Y) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact hdense.closure_eq
  intro y
  have : y ∈ Set.range (T : X → Y) := by rw [huniv]; trivial
  exact this

/-- the bounded inverse: the solution operator of the estimate -/
noncomputable def equivOfEstimate [CompleteSpace Y] (hK : IsCompactOperator K)
    (hest : APriori T K C) (hinj : Function.Injective (T : X → Y))
    (hdense : Dense (Set.range (T : X → Y))) : X ≃L[ℝ] Y :=
  ContinuousLinearEquiv.ofBijective T
    (by
      rw [LinearMap.ker_eq_bot]
      exact hinj)
    (by
      rw [LinearMap.range_eq_top]
      exact (bijective_of_estimate hK hest hinj hdense).2)

end SteklovLean.Peetre

section AxiomCheck
/-- info: 'SteklovLean.Peetre.apriori_of_dense_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.apriori_of_dense_set
/-- info: 'SteklovLean.Peetre.apriori_of_dense_set_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.apriori_of_dense_set_sq
/-- info: 'SteklovLean.Peetre.finiteDimensional_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.finiteDimensional_ker
/-- info: 'SteklovLean.Peetre.exists_bound_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.exists_bound_of_disjoint
/-- info: 'SteklovLean.Peetre.isClosed_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.isClosed_range
/-- info: 'SteklovLean.Peetre.equivOfEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Peetre.equivOfEstimate
end AxiomCheck
