module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Basic
public import SteklovLean.CylindricalEnd
public import SteklovLean.PMapSpectral
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# A separated-mode half-cylinder resolver model

`SteklovLean.HalfLine` is non-compact but its boundary is a point, so its Steklov spectrum is a
single number.  This file gives an infinite-dimensional algebraic model with the shape needed by
`SteklovLean.Basic`: reciprocal mode weights tend to zero, so the resolver is compact and its
resolver-defined eigenvalues are unbounded.

The surface is the half cylinder `[0,∞) × N` over the cross-section `N` of
`SteklovLean.CylindricalEnd`.  In the intended separated PDE, the harmonic extension of the `k`-th mode of a
boundary datum is `e^{-√λ_k t}` — the decaying solution, the only one the weight admits by
`inWeighted_decayMode_iff` — and its inward normal derivative at the boundary is `√λ_k` times its
value.  This motivates the reciprocal diagonal resolver on `ℓ²` analysed below.

The model here excludes the constant mode, and that is not a technicality: at `λ = 0` the two indicial roots
collide, and `CylindricalEnd.inWeighted_linMode_iff` shows both solutions become admissible at
once for every `δ < 0` and neither for `δ ≥ 0` — there is no weight for which that mode is
well posed without augmentation.  Paper 1 does **not** discard this mode: it retains the constant
and logarithmic solutions in the asymptotic data and normalizes the resulting finite-dimensional
ambiguity.

## Limitations

No manifold, Laplacian, harmonic-extension assembly, conormal trace, or geometric
Dirichlet-to-Neumann operator is constructed here.  The positive-mode reciprocal diagonal now has
an actual unbounded `LinearPMap` inverse on its range, with both inverse identities proved; this
is still a sequence-space model and not a PDE resolvent theorem. The zero mode is handled
separately in `SteklovLean.EndDecay` and must remain separate in any transfer to Paper 1.

## Main results

* `diagCLM` — the diagonal operator on `ℓ²`, its symmetry, its eigenvalues, and its compactness
  when the weights tend to zero.  Mathlib has `lp` but no diagonal operators on it.
* `isCompactOperator_of_finiteDimensional_range` — finite rank implies compact, which Mathlib
  states nowhere.
* `halfCylinderSetup` — a resolver-only `SteklovSetup` on an infinite-dimensional boundary space,
  requiring every retained root to be positive so its diagonal map is pole-free rather than a
  pseudoinverse at a zero mode.
* `positiveModeDtn` — the same positive-mode diagonal inverted as an actual unbounded
  `LinearPMap`, whose domain is the resolver range and whose two inverse identities are proved.
* `steklovEigenvalue_iff` — the model's resolver-defined eigenvalues are exactly `{√λ_k}`.
* `exists_steklovEigenvalue_gt` — those model eigenvalues are unbounded above.
* `circleCS`, `steklovEigenvalue_circle_iff` — over the positive **circle** modes, the model
  sequence is computed in closed form to be `{1, 2, 3, …}`.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace SteklovLean.HalfCylinder

/-- the boundary space: `L²(N)` written in the basis of modes -/
abbrev L2 (I : Type*) := lp (fun _ : I => ℝ) 2

variable {I : Type*}

/-! ## 1. Finite rank implies compact

Mathlib has compact operators and it has finite-dimensional ranges, but nowhere the statement that
the second implies the first. -/

theorem isCompactOperator_of_finiteDimensional_range {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (h : FiniteDimensional ℝ (LinearMap.range (T : E →ₗ[ℝ] F))) :
    IsCompactOperator (T : E → F) := by
  set R := LinearMap.range (T : E →ₗ[ℝ] F) with hR
  have : FiniteDimensional ℝ R := h
  set T' : E →L[ℝ] R := T.codRestrict R (fun x ↦ LinearMap.mem_range_self _ x) with hT'
  have h1 : IsCompactOperator (T' : E → R) := isCompactOperator_of_locallyCompactSpace_dom T'
  have h2 : IsCompactOperator ((R.subtypeL : R →L[ℝ] F) ∘ (T' : E → R)) := h1.clm_comp _
  exact h2

/-! ## 2. The diagonal operator on `ℓ²` -/

theorem toReal_two : ((2 : ℝ≥0∞)).toReal = 2 := by norm_num

/-- the coordinatewise product, before it is known to stay in `ℓ²` -/
def diagFun (w : I → ℝ) (v : L2 I) : I → ℝ := fun i ↦ w i * v i

theorem memℓp_diagFun {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (v : L2 I) :
    Memℓp (diagFun w v) 2 := by
  refine memℓp_gen ?_
  have hv : Summable fun i ↦ ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal :=
    (lp.hasSum_norm (by norm_num) v).summable
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hv.mul_left (C ^ (2:ℝ)))
  have hC : 0 ≤ C := le_trans (abs_nonneg (w i)) (hw i)
  have h1 : ‖diagFun w v i‖ ≤ C * ‖(v : I → ℝ) i‖ := by
    rw [diagFun, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  calc ‖diagFun w v i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ (C * ‖(v : I → ℝ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    _ = C ^ (2:ℝ) * ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
        rw [toReal_two, Real.mul_rpow hC (norm_nonneg _)]

/-- the diagonal operator `v ↦ (w i ⬝ v i)` as a linear map -/
def diagLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) : L2 I →ₗ[ℝ] L2 I where
  toFun v := ⟨diagFun w v, memℓp_diagFun hw v⟩
  map_add' x y := by
    refine lp.ext ?_
    funext i
    simp only [diagFun, Pi.add_apply, lp.coeFn_add]
    ring
  map_smul' c x := by
    refine lp.ext ?_
    funext i
    simp only [diagFun, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem diagLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (v : L2 I) (i : I) :
    (diagLM w C hw v : I → ℝ) i = w i * v i := rfl

theorem norm_diagLM_le {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C) (v : L2 I) :
    ‖diagLM w C hw v‖ ≤ C * ‖v‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) ?_
  intro s
  have hle : ∀ i ∈ s, ‖(diagLM w C hw v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ C ^ (2:ℝ) * ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
    intro i _
    have h1 : ‖(diagLM w C hw v : I → ℝ) i‖ ≤ C * ‖(v : I → ℝ) i‖ := by
      rw [diagLM_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    calc ‖(diagLM w C hw v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal
        ≤ (C * ‖(v : I → ℝ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
      _ = C ^ (2:ℝ) * ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
          rw [toReal_two, Real.mul_rpow hC (norm_nonneg _)]
  calc ∑ i ∈ s, ‖(diagLM w C hw v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ ∑ i ∈ s, C ^ (2:ℝ) * ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal :=
        Finset.sum_le_sum hle
    _ = C ^ (2:ℝ) * ∑ i ∈ s, ‖(v : I → ℝ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
        rw [Finset.mul_sum]
    _ ≤ C ^ (2:ℝ) * ‖v‖ ^ ((2 : ℝ≥0∞)).toReal := by
        have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
        have hCpos : (0:ℝ) ≤ C ^ (2:ℝ) := Real.rpow_nonneg hC _
        exact mul_le_mul_of_nonneg_left this hCpos
    _ = (C * ‖v‖) ^ ((2 : ℝ≥0∞)).toReal := by
        rw [toReal_two, Real.mul_rpow hC (norm_nonneg _)]

/-- **the diagonal operator on `ℓ²`.**  Mathlib has `lp` but nothing that multiplies coordinates
by a bounded sequence. -/
def diagCLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C) : L2 I →L[ℝ] L2 I :=
  (diagLM w C hw).mkContinuous C (norm_diagLM_le hw hC)

@[simp]
theorem diagCLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (v : L2 I) (i : I) : (diagCLM w C hw hC v : I → ℝ) i = w i * v i := rfl

/-- the diagonal operator is symmetric: the model is real, so the weights are their own
conjugates -/
theorem isSymmetric_diagCLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C) :
    ((diagCLM w C hw hC : L2 I →L[ℝ] L2 I) : L2 I →ₗ[ℝ] L2 I).IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun i ↦ ?_)
  simp only [ContinuousLinearMap.coe_coe, diagCLM_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  ring

/-- **The spectrum of a diagonal operator is exactly the set of its weights.** -/
theorem hasEigenvalue_diagCLM_iff [DecidableEq I] (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (μ : ℝ) :
    Module.End.HasEigenvalue
      ((diagCLM w C hw hC : L2 I →L[ℝ] L2 I) : Module.End ℝ (L2 I)) μ ↔ ∃ i, w i = μ := by
  constructor
  · intro h
    obtain ⟨v, hmem, hne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hex : ∃ i, (v : I → ℝ) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (lp.ext (funext hcon))
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hcoord : w i * (v : I → ℝ) i = μ * (v : I → ℝ) i := by
      have := congrFun (congrArg (fun z : L2 I ↦ (z : I → ℝ)) hmem) i
      simpa [lp.coeFn_smul] using this
    exact mul_right_cancel₀ hi hcoord
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := lp.single 2 i (1:ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      refine lp.ext (funext fun j ↦ ?_)
      simp only [ContinuousLinearMap.coe_coe, diagCLM_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    · intro hcon
      have := congrFun (congrArg (fun z : L2 I ↦ (z : I → ℝ)) hcon) i
      rw [lp.single_apply_self] at this
      exact one_ne_zero this

/-! ## 3. Compactness

A diagonal operator whose weights tend to zero is a norm limit of finite-rank ones. -/

theorem norm_sub_diagCLM_le {w w' : I → ℝ} {C C' D : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (hw' : ∀ i, |w' i| ≤ C') (hC' : 0 ≤ C') (hD : 0 ≤ D) (h : ∀ i, |w i - w' i| ≤ D) :
    ‖diagCLM w C hw hC - diagCLM w' C' hw' hC'‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ hD (fun v ↦ ?_)
  have hEq : (diagCLM w C hw hC - diagCLM w' C' hw' hC') v
      = diagCLM (fun i ↦ w i - w' i) D h hD v := by
    refine lp.ext (funext fun i ↦ ?_)
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, diagCLM_apply]
    ring
  rw [hEq]
  exact norm_diagLM_le h hD v

theorem finiteDimensional_range_diagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (s : Finset I) (hsupp : ∀ i, i ∉ s → w i = 0) :
    FiniteDimensional ℝ
      (LinearMap.range ((diagCLM w C hw hC : L2 I →L[ℝ] L2 I) : L2 I →ₗ[ℝ] L2 I)) := by
  set R := LinearMap.range ((diagCLM w C hw hC : L2 I →L[ℝ] L2 I) : L2 I →ₗ[ℝ] L2 I) with hRdef
  set ev : L2 I →ₗ[ℝ] (↥(s : Set I) → ℝ) :=
    { toFun := fun v i ↦ (v : I → ℝ) i.1
      map_add' := fun x y ↦ by funext i; simp
      map_smul' := fun c x ↦ by funext i; simp } with hev
  refine FiniteDimensional.of_injective (ev.comp R.subtype) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hker
  obtain ⟨v, hv⟩ := hx
  have hzero : (x : I → ℝ) = 0 := by
    funext i
    by_cases hi : i ∈ s
    · have := congrFun (congrArg (fun z : (↥(s : Set I) → ℝ) ↦ z) hker) ⟨i, hi⟩
      simpa [hev] using this
    · have hxi : (x : I → ℝ) i = w i * (v : I → ℝ) i := by
        rw [← hv]
        rfl
      rw [hxi, hsupp i hi, zero_mul]
      rfl
  exact Submodule.coe_eq_zero.1 (lp.ext hzero)

/-- **A diagonal operator with weights tending to zero is compact.**  Applied to reciprocal mode
weights, this gives the compact diagonal map that motivates the intended half-cylinder resolver.
No PDE or two-sided resolvent identity is asserted by this theorem. -/
theorem isCompactOperator_diagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (h0 : Tendsto w cofinite (𝓝 0)) :
    IsCompactOperator ((diagCLM w C hw hC : L2 I →L[ℝ] L2 I) : L2 I → L2 I) := by
  have hset : IsClosed {f : L2 I →L[ℝ] L2 I | IsCompactOperator (f : L2 I → L2 I)} :=
    isClosed_setOfPred_isCompactOperator
  suffices hmem : diagCLM w C hw hC ∈
      closure {f : L2 I →L[ℝ] L2 I | IsCompactOperator (f : L2 I → L2 I)} by
    rwa [hset.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hfin : {i | ¬ |w i| < ε / 2}.Finite := by
    have hev : ∀ᶠ i in cofinite, |w i| < ε / 2 := by
      have hb := h0 (Metric.ball_mem_nhds (0:ℝ) (by linarith : (0:ℝ) < ε / 2))
      filter_upwards [hb] with i hi
      simpa [Real.dist_eq] using hi
    exact eventually_cofinite.1 hev
  obtain ⟨s, hs⟩ : ∃ s : Finset I, ∀ i, i ∉ s → |w i| ≤ ε / 2 := by
    refine ⟨hfin.toFinset, fun i hi ↦ ?_⟩
    by_contra hcon
    exact hi (hfin.mem_toFinset.2 (fun hlt ↦ hcon hlt.le))
  have hw'bd : ∀ i, |(if i ∈ s then w i else 0)| ≤ C := by
    intro i
    have hCnn : 0 ≤ C := le_trans (abs_nonneg (w i)) (hw i)
    by_cases hi : i ∈ s
    · simpa [hi] using hw i
    · simpa [hi] using hCnn
  refine ⟨diagCLM (fun i ↦ if i ∈ s then w i else 0) C hw'bd hC, ?_, ?_⟩
  · refine isCompactOperator_of_finiteDimensional_range _
      (finiteDimensional_range_diagCLM hw'bd hC s ?_)
    intro i hi
    simp [hi]
  · have hdiff : ∀ i, |w i - (if i ∈ s then w i else 0)| ≤ ε / 2 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, sub_self, abs_zero]
        linarith
      · simpa [hi] using hs i hi
    have hle := norm_sub_diagCLM_le hw hC hw'bd hC (by linarith : (0:ℝ) ≤ ε / 2) hdiff
    rw [dist_eq_norm]
    linarith

/-! ## 4. The half cylinder -/

open SteklovLean.CylindricalEnd

variable (X : CrossSection)

/-- The reciprocal mode weights `1/√λ_k`, intended as resolvent weights away from zero roots. -/
def invRoot (k : ℕ) : ℝ := (X.root k)⁻¹

theorem tendsto_invRoot : Tendsto (invRoot X) atTop (𝓝 0) :=
  X.tendsto_root.inv_tendsto_atTop

/-- A uniform reciprocal-weight bound used to define the diagonal continuous linear map. -/
def invRootBound : ℝ := sSup (Set.range fun k ↦ |invRoot X k|)

theorem bddAbove_invRoot : BddAbove (Set.range fun k ↦ |invRoot X k|) :=
  (tendsto_invRoot X).abs.bddAbove_range

theorem le_invRootBound (k : ℕ) : |invRoot X k| ≤ invRootBound X :=
  le_csSup (bddAbove_invRoot X) ⟨k, rfl⟩

theorem invRootBound_nonneg : 0 ≤ invRootBound X :=
  le_trans (abs_nonneg _) (le_invRootBound X 0)

/-- **The separated-mode resolver over `N`, as a `SteklovSetup`.**  The boundary space is `ℓ²` in the basis
of modes; the embedding of the graph space into it, once both are written in that basis, is
`diag(1/√λ_k)`, which is compact exactly because `√λ_k → ∞`.

The positivity premise is semantically load-bearing even though the resolver-only
`SteklovSetup` fields do not consume it: it excludes `0⁻¹ = 0`, which would turn this diagonal map
into a pseudoinverse at a pole.  No two-sided inverse theorem is claimed here. -/
def halfCylinderSetup (_hpos : ∀ k, 0 < X.root k) : SteklovSetup (L2 ℕ) (L2 ℕ) where
  emb := diagCLM (invRoot X) (invRootBound X) (le_invRootBound X) (invRootBound_nonneg X)
  emb_compact := by
    refine isCompactOperator_diagCLM _ _ ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_invRoot X
  sol := ContinuousLinearMap.id ℝ (L2 ℕ)
  lam := 0
  symm := by
    have h := isSymmetric_diagCLM (invRoot X) (invRootBound X) (le_invRootBound X)
      (invRootBound_nonneg X)
    intro x y
    exact h x y

/-! ## 4. The positive-mode Dirichlet-to-Neumann map as an unbounded operator

The compact diagonal used by `halfCylinderSetup` is not merely retained as a resolver witness:
when every root is positive, its partial-map inverse is an actual `LinearPMap` with the range of
that diagonal as its domain.  This is the positive-mode flat DtN model.  It intentionally still
does not assemble a cylinder PDE, include the zero mode, or identify its domain with a geometric
boundary Sobolev space. -/

/-- The bounded compact resolver on the positive separated modes. -/
def positiveModeResolver (X : CrossSection) : L2 ℕ →L[ℝ] L2 ℕ :=
  diagCLM (invRoot X) (invRootBound X) (le_invRootBound X) (invRootBound_nonneg X)

/-- The positive-mode flat Dirichlet-to-Neumann operator, as the partial-map inverse of the
compact reciprocal diagonal. Its domain is therefore the actual range of that resolver, rather
than an everywhere-defined pseudoinverse. -/
noncomputable def positiveModeDtn (X : CrossSection) : L2 ℕ →ₗ.[ℝ] L2 ℕ :=
  ((positiveModeResolver X).toPMap ⊤).inverse

/-- The actual domain of the positive-mode unbounded DtN map is exactly the range of the compact
reciprocal diagonal.  This is an equality of submodules of the actual `ℓ²` boundary space. -/
theorem positiveModeDtn_domain (X : CrossSection) :
    (positiveModeDtn X).domain = LinearMap.range (positiveModeResolver X).toLinearMap := by
  rw [positiveModeDtn, LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

/-- Positivity of the retained roots makes the reciprocal diagonal injective. This is precisely
where excluding the zero mode is used; no `0⁻¹ = 0` convention is allowed to stand in for an
inverse. -/
theorem positiveModeResolver_injective (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    Function.Injective (positiveModeResolver X) := by
  intro v w hv
  apply lp.ext
  funext k
  have hcoord := congrFun (congrArg (fun z : L2 ℕ ↦ (z : ℕ → ℝ)) hv) k
  rw [positiveModeResolver, diagCLM_apply] at hcoord
  exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt (hpos k))) hcoord

/-- The partial-map resolver has trivial kernel on positive modes, so its inverse has the
ordinary graph rather than a quotient by a kernel. -/
theorem positiveModeResolver_pmap_ker_eq_bot (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    ((positiveModeResolver X).toPMap ⊤).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply positiveModeResolver_injective X hpos
  change positiveModeResolver X (x : L2 ℕ) = 0 at hx
  change positiveModeResolver X (x : L2 ℕ) = positiveModeResolver X 0
  rw [hx, map_zero]

/-- Every resolver value belongs to the actual domain of the positive-mode unbounded DtN map. -/
theorem mem_positiveModeDtn_domain_resolver (X : CrossSection) (y : L2 ℕ) :
    positiveModeResolver X y ∈ (positiveModeDtn X).domain := by
  rw [positiveModeDtn, LinearPMap.inverse_domain]
  exact ⟨⟨y, Submodule.mem_top⟩, rfl⟩

/-- On the range of the compact resolver, the actual partial-map DtN recovers the input exactly.
This is a two-space inverse identity for the constructed flat positive-mode operator, not a
claim about a geometric harmonic extension. -/
theorem positiveModeDtn_apply_resolver (X : CrossSection) (hpos : ∀ k, 0 < X.root k)
    (y : L2 ℕ) :
    positiveModeDtn X ⟨positiveModeResolver X y, mem_positiveModeDtn_domain_resolver X y⟩ = y := by
  change ((positiveModeResolver X).toPMap ⊤).inverse
    ⟨positiveModeResolver X y, mem_positiveModeDtn_domain_resolver X y⟩ = y
  exact LinearPMap.inverse_apply_eq (positiveModeResolver_pmap_ker_eq_bot X hpos)
    (x := ⟨y, Submodule.mem_top⟩) rfl

/-- Conversely, applying the compact resolver after the actual unbounded positive-mode DtN map
recovers every element of its domain. Together with `positiveModeDtn_apply_resolver`, this records
both inverse identities without replacing the partial operator by an everywhere-defined map. -/
theorem positiveModeResolver_apply_positiveModeDtn (X : CrossSection)
    (hpos : ∀ k, 0 < X.root k) (x : (positiveModeDtn X).domain) :
    positiveModeResolver X (positiveModeDtn X x) = (x : L2 ℕ) := by
  have hxinv : (x : L2 ℕ) ∈ ((positiveModeResolver X).toPMap ⊤).inverse.domain := by
    simpa only [positiveModeDtn] using x.property
  let x' : ((positiveModeResolver X).toPMap ⊤).inverse.domain := ⟨x, hxinv⟩
  have hxrange := hxinv
  rw [LinearPMap.inverse_domain] at hxrange
  rcases hxrange with ⟨y, hy⟩
  have hinv : ((positiveModeResolver X).toPMap ⊤).inverse x' = y :=
    LinearPMap.inverse_apply_eq (positiveModeResolver_pmap_ker_eq_bot X hpos) hy
  change (positiveModeResolver X) (((positiveModeResolver X).toPMap ⊤).inverse x') = (x : L2 ℕ)
  rw [hinv]
  exact hy

/-- The actual positive-mode DtN partial map is formally symmetric.  This is a statement
about its exact resolver-range domain in `ℓ²`: it uses symmetry and injectivity of the reciprocal
diagonal, not a Green identity or a geometric conormal trace. -/
theorem positiveModeDtn_isFormalAdjoint (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    (positiveModeDtn X).IsFormalAdjoint (positiveModeDtn X) := by
  intro x y
  have hxrange : (x : L2 ℕ) ∈ LinearMap.range (positiveModeResolver X).toLinearMap := by
    rw [← positiveModeDtn_domain]
    exact x.property
  have hyrange : (y : L2 ℕ) ∈ LinearMap.range (positiveModeResolver X).toLinearMap := by
    rw [← positiveModeDtn_domain]
    exact y.property
  rcases hxrange with ⟨a, ha⟩
  rcases hyrange with ⟨b, hb⟩
  have hma : positiveModeResolver X a ∈ (positiveModeDtn X).domain :=
    mem_positiveModeDtn_domain_resolver X a
  have hmb : positiveModeResolver X b ∈ (positiveModeDtn X).domain :=
    mem_positiveModeDtn_domain_resolver X b
  have hx : x = ⟨positiveModeResolver X a, hma⟩ :=
    Subtype.ext ha.symm
  have hy : y = ⟨positiveModeResolver X b, hmb⟩ :=
    Subtype.ext hb.symm
  rw [hx, hy]
  rw [positiveModeDtn_apply_resolver X hpos, positiveModeDtn_apply_resolver X hpos]
  exact (isSymmetric_diagCLM (invRoot X) (invRootBound X) (le_invRootBound X)
    (invRootBound_nonneg X) a b).symm

/-- The exact domain of the positive-mode DtN model is dense in the ambient `ℓ²` space.
Equivalently, the compact positive reciprocal diagonal has dense range; symmetry turns a vector
orthogonal to that range into a vector in its kernel, and strict positivity makes that kernel
trivial.  This is sequence-space density only, not density of a geometric `H¹(∂Σ)`. -/
theorem positiveModeDtn_dense_domain (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    Dense ((positiveModeDtn X).domain : Set (L2 ℕ)) := by
  rw [positiveModeDtn_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have h0 : ∀ x : L2 ℕ, inner ℝ (positiveModeResolver X x) y = (0 : ℝ) := fun x =>
    (Submodule.mem_orthogonal _ y).mp hy _ ⟨x, rfl⟩
  have h1 : ∀ x : L2 ℕ, inner ℝ x (positiveModeResolver X y) = (0 : ℝ) := by
    intro x
    have hsymm := isSymmetric_diagCLM (invRoot X) (invRootBound X) (le_invRootBound X)
      (invRootBound_nonneg X) x y
    calc inner ℝ x (positiveModeResolver X y)
        = inner ℝ (positiveModeResolver X x) y := by
          simpa only [positiveModeResolver, ContinuousLinearMap.coe_coe] using hsymm.symm
      _ = 0 := h0 x
  have h2 : positiveModeResolver X y = 0 :=
    inner_self_eq_zero.mp (h1 (positiveModeResolver X y))
  exact positiveModeResolver_injective X hpos (by rw [h2, map_zero])

/-- The positive-mode sequence-space model satisfies the genuine unbounded-operator package:
its compact reciprocal diagonal is a two-sided resolvent at the real point zero.  This packages
only the retained flat modes; it does not supply Paper 1's geometric DtN realization. -/
noncomputable def positiveModeOperator (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    SteklovLean.PMapSpectral.SteklovOperator (L2 ℕ) where
  S := positiveModeDtn X
  dense_domain := positiveModeDtn_dense_domain X hpos
  symm := positiveModeDtn_isFormalAdjoint X hpos
  lam := 0
  R := positiveModeResolver X
  R_compact := by
    refine isCompactOperator_diagCLM _ _ ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_invRoot X
  R_mem := mem_positiveModeDtn_domain_resolver X
  R_right := fun x => by
    simp only [zero_smul, add_zero]
    exact positiveModeDtn_apply_resolver X hpos x
  R_left := fun x => by
    simp only [zero_smul, add_zero]
    exact positiveModeResolver_apply_positiveModeDtn X hpos x

/-- The constructed positive-mode partial DtN is self-adjoint as an actual `LinearPMap`.
This invokes the checked real-resolvent criterion on the model package above, not a geometric
Green formula. -/
theorem positiveModeDtn_isSelfAdjoint (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    IsSelfAdjoint (positiveModeDtn X) :=
  SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint (D := positiveModeOperator X hpos)

/-- The positive-mode partial DtN is nonnegative in the actual `ℓ²` inner product.  After
writing a domain element as a resolver value, this is the nonnegative diagonal sum with weights
`1 / sqrt(lambda_k)`.  It is a flat positive-mode statement only, not the paper's Gårding
estimate for the geometric Dirichlet-to-Neumann map. -/
theorem inner_positiveModeDtn_nonneg (X : CrossSection) (hpos : ∀ k, 0 < X.root k)
    (x : (positiveModeDtn X).domain) :
    0 ≤ inner ℝ (positiveModeDtn X x) (x : L2 ℕ) := by
  have hxrange : (x : L2 ℕ) ∈ LinearMap.range (positiveModeResolver X).toLinearMap := by
    rw [← positiveModeDtn_domain]
    exact x.property
  rcases hxrange with ⟨y, hy⟩
  have hymem : positiveModeResolver X y ∈ (positiveModeDtn X).domain :=
    mem_positiveModeDtn_domain_resolver X y
  have hx : x = ⟨positiveModeResolver X y, hymem⟩ := Subtype.ext hy.symm
  rw [hx, positiveModeDtn_apply_resolver X hpos]
  rw [lp.inner_eq_tsum]
  refine tsum_nonneg fun k ↦ ?_
  simp only [positiveModeResolver, diagCLM_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  have hweight : 0 ≤ invRoot X k := by
    rw [invRoot]
    exact inv_nonneg.mpr (le_of_lt (hpos k))
  nlinarith [sq_nonneg (y k)]

/-- The constructed flat positive-mode operator satisfies the exact Gårding lower bound with
constant zero.  This closes the lower-bound hypothesis for this model package only; no claim is
made for the geometric Paper 1 operator. -/
theorem positiveModeOperator_formBddBelow_zero (X : CrossSection) (hpos : ∀ k, 0 < X.root k) :
    (positiveModeOperator X hpos).FormBddBelow 0 := by
  intro x
  simpa [positiveModeOperator] using inner_positiveModeDtn_nonneg X hpos x

/-- Every eigenvalue of the positive-mode flat DtN model is nonnegative.  This is the spectral
consequence of the model's proved zero Gårding constant, not a lower bound for Paper 1's
geometric Steklov operator. -/
theorem positiveModeOperator_eigenvalue_nonneg (X : CrossSection) (hpos : ∀ k, 0 < X.root k)
    {σ : ℝ} (hσ : (positiveModeOperator X hpos).IsEigenvalue σ) : 0 ≤ σ := by
  simpa using SteklovLean.PMapSpectral.SteklovOperator.le_of_isEigenvalue
    (D := positiveModeOperator X hpos) (positiveModeOperator_formBddBelow_zero X hpos) hσ

/-- Any injective enumeration of eigenvalues of the flat positive-mode DtN model tends to
`+∞`.  Compact resolvent, self-adjointness, and the zero Gårding bound are all genuine inputs to
this conclusion, but the conclusion remains entirely in the separated sequence-space model. -/
theorem positiveModeOperator_eigenvalue_tendsto_atTop (X : CrossSection)
    (hpos : ∀ k, 0 < X.root k) (σ : ℕ → ℝ) (hinj : Function.Injective σ)
    (heig : ∀ n, (positiveModeOperator X hpos).IsEigenvalue (σ n)) :
    Filter.Tendsto σ Filter.atTop Filter.atTop :=
  SteklovLean.PMapSpectral.SteklovOperator.tendsto_atTop
    (D := positiveModeOperator X hpos) (positiveModeOperator_formBddBelow_zero X hpos) σ hinj heig

/-- **The resolver-defined model eigenvalues are exactly `{√λ_k}`.**  This is a theorem about
`SteklovSetup.steklovEigenvalue`, not yet about a PDE `LinearPMap`. -/
theorem steklovEigenvalue_iff (hpos : ∀ k, 0 < X.root k) (σ : ℝ) :
    (halfCylinderSetup X hpos).steklovEigenvalue σ ↔ ∃ k, σ = X.root k := by
  have hres : (halfCylinderSetup X hpos).resolvent
      = diagCLM (invRoot X) (invRootBound X) (le_invRootBound X) (invRootBound_nonneg X) := by
    rw [SteklovSetup.resolvent]
    exact ContinuousLinearMap.comp_id _
  rw [SteklovSetup.steklovEigenvalue, hres]
  have hlam : σ + (halfCylinderSetup X hpos).lam = σ := by
    show σ + (0:ℝ) = σ
    ring
  rw [hlam, hasEigenvalue_diagCLM_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (inv_inj.1 hk).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- **The resolver-defined model eigenvalues are unbounded above.** -/
theorem exists_steklovEigenvalue_gt (hpos : ∀ k, 0 < X.root k) (M : ℝ) :
    ∃ σ, (halfCylinderSetup X hpos).steklovEigenvalue σ ∧ M < σ := by
  obtain ⟨k, hk⟩ := (X.tendsto_root.eventually_gt_atTop M).exists
  exact ⟨X.root k, (steklovEigenvalue_iff X hpos _).2 ⟨k, rfl⟩, hk⟩

/-- **With the constant mode removed, every Steklov eigenvalue is positive.**  If the constant
mode is kept, `λ_k = 0` puts `σ = 0` into the spectrum — and that is exactly the degenerate double
indicial root of `CylindricalEnd.inWeighted_linMode_iff`, where *both* solutions are admissible for
every `δ < 0` and neither for `δ ≥ 0`, so no weight makes that mode well posed without an
augmentation.  Paper 1 retains and normalizes this finite-dimensional zero-mode ambiguity. -/
theorem steklovEigenvalue_pos (hpos : ∀ k, 0 < X.root k) {σ : ℝ}
    (h : (halfCylinderSetup X hpos).steklovEigenvalue σ) : 0 < σ := by
  obtain ⟨k, rfl⟩ := (steklovEigenvalue_iff X hpos σ).1 h
  exact hpos k

/-- and every one of them has a finite-dimensional eigenspace, by the general theorem -/
theorem finiteDimensional_eigenspace_halfCylinder (hpos : ∀ k, 0 < X.root k)
    {σ : ℝ} (hσ : σ ≠ 0) :
    FiniteDimensional ℝ
      (Module.End.eigenspace ((halfCylinderSetup X hpos).resolvent : Module.End ℝ (L2 ℕ)) σ⁻¹) := by
  have hlam : σ + (halfCylinderSetup X hpos).lam = σ := by
    show σ + (0:ℝ) = σ
    ring
  have hne : σ + (halfCylinderSetup X hpos).lam ≠ 0 := by
    rw [hlam]
    exact hσ
  have h := (halfCylinderSetup X hpos).finiteDimensional_eigenspace (σ := σ) hne
  rwa [hlam] at h

/-! ## 5. Over the circle, in closed form

`CrossSection` is a hypothesis until something satisfies it.  The circle does: the eigenvalues of
`-d²/dθ²` on `S¹` are `k²` for `k ∈ ℤ`, so with the constant mode removed they are `k²` for `k ≥ 1`,
each with multiplicity two.  Indexing by `⌊k/2⌋ + 1` lists exactly that, multiplicity included. -/

/-- the cross-section of the half cylinder over the circle: `k²` for `k ≥ 1`, each twice -/
def circleCS : CrossSection where
  lam := fun k ↦ (((k / 2 : ℕ) : ℝ) + 1) ^ 2
  lam_nonneg := fun k ↦ by positivity
  tendsto_lam := by
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hk : k ≤ 2 * (k / 2) + 1 := by omega
    have hk' : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hk
    have hnn : (0:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

@[simp] theorem circleCS_root (k : ℕ) : circleCS.root k = ((k / 2 : ℕ) : ℝ) + 1 := by
  show √((((k / 2 : ℕ) : ℝ) + 1) ^ 2) = ((k / 2 : ℕ) : ℝ) + 1
  exact Real.sqrt_sq (by positivity)

theorem circleCS_root_pos (k : ℕ) : 0 < circleCS.root k := by
  rw [circleCS_root]
  positivity

/-- **The resolver-defined model eigenvalues over the positive circle modes are exactly
`{1, 2, 3, …}`.** -/
theorem steklovEigenvalue_circle_iff (σ : ℝ) :
    (halfCylinderSetup circleCS circleCS_root_pos).steklovEigenvalue σ
      ↔ ∃ n : ℕ, σ = (n : ℝ) + 1 := by
  rw [steklovEigenvalue_iff circleCS circleCS_root_pos]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k / 2, circleCS_root k⟩
  · rintro ⟨n, rfl⟩
    refine ⟨2 * n, ?_⟩
    rw [circleCS_root]
    congr 2
    omega

/-- and each of them is positive: the constant mode really was removed -/
theorem steklovEigenvalue_circle_pos {σ : ℝ}
    (h : (halfCylinderSetup circleCS circleCS_root_pos).steklovEigenvalue σ) : 0 < σ :=
  steklovEigenvalue_pos circleCS circleCS_root_pos h

end SteklovLean.HalfCylinder

section AxiomCheck
/-- info: 'SteklovLean.HalfCylinder.halfCylinderSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.halfCylinderSetup
/-- info: 'SteklovLean.HalfCylinder.positiveModeResolver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeResolver
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn_domain
/-- info: 'SteklovLean.HalfCylinder.positiveModeResolver_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeResolver_injective
/-- info: 'SteklovLean.HalfCylinder.positiveModeResolver_pmap_ker_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeResolver_pmap_ker_eq_bot
/-- info: 'SteklovLean.HalfCylinder.mem_positiveModeDtn_domain_resolver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.mem_positiveModeDtn_domain_resolver
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn_apply_resolver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn_apply_resolver
/-- info: 'SteklovLean.HalfCylinder.positiveModeResolver_apply_positiveModeDtn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeResolver_apply_positiveModeDtn
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn_isFormalAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn_isFormalAdjoint
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn_dense_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn_dense_domain
/-- info: 'SteklovLean.HalfCylinder.positiveModeOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeOperator
/-- info: 'SteklovLean.HalfCylinder.positiveModeDtn_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeDtn_isSelfAdjoint
/-- info: 'SteklovLean.HalfCylinder.inner_positiveModeDtn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.inner_positiveModeDtn_nonneg
/-- info: 'SteklovLean.HalfCylinder.positiveModeOperator_formBddBelow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeOperator_formBddBelow_zero
/-- info: 'SteklovLean.HalfCylinder.positiveModeOperator_eigenvalue_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeOperator_eigenvalue_nonneg
/-- info: 'SteklovLean.HalfCylinder.positiveModeOperator_eigenvalue_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.positiveModeOperator_eigenvalue_tendsto_atTop
/-- info: 'SteklovLean.HalfCylinder.isCompactOperator_of_finiteDimensional_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.isCompactOperator_of_finiteDimensional_range
/-- info: 'SteklovLean.HalfCylinder.hasEigenvalue_diagCLM_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.hasEigenvalue_diagCLM_iff
/-- info: 'SteklovLean.HalfCylinder.isCompactOperator_diagCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.isCompactOperator_diagCLM
/-- info: 'SteklovLean.HalfCylinder.steklovEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.steklovEigenvalue_iff
/-- info: 'SteklovLean.HalfCylinder.exists_steklovEigenvalue_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.exists_steklovEigenvalue_gt
/-- info: 'SteklovLean.HalfCylinder.steklovEigenvalue_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.steklovEigenvalue_pos
/-- info: 'SteklovLean.HalfCylinder.steklovEigenvalue_circle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfCylinder.steklovEigenvalue_circle_iff
end AxiomCheck
