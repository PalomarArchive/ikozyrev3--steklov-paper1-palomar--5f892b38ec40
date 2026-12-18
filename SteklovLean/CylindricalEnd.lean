module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Indicial
public import SteklovLean.HalfLine

@[expose] public section

/-!
# A cylindrical end, mode by mode: where the exceptional weights come from

`SteklovLean.HalfLine` is the smallest non-compact example, and there the end is a half line: the
cross-section is a point, there is one mode, and the indicial roots are `±1`.  A real end of an
exterior free-boundary minimal surface is a cylinder `[0,∞) × N` over a compact cross-section `N`,
and separating variables turns the model operator into **one half-line problem per eigenvalue** of
the cross-section: on the mode with eigenvalue `λ_k` it is `-u'' + λ_k u`, whose indicial roots are
`±√λ_k` by `SteklovLean.Indicial`.

Everything Lockhart–McOwen says about weights is a statement about that family of roots, and this
file proves it:

* the exceptional weights form a **discrete closed set** (`finite_indicialRoots_inter`,
  `isClosed_indicialRoots`) — only finitely many in any bounded range, because `λ_k → ∞`;
* the constant of the model estimate on mode `k` **tends to zero** (`tendsto_greenBound`), so it is
  bounded uniformly over the modes (`exists_uniform_greenBound`).  This is the arithmetic input to
  assembling the mode-by-mode inverses into a bounded operator on the end — the assembly itself,
  and the parametrix `SteklovLean.Perturbation` would perturb, are NOT built here;
* the kernel of the model on the end is **locally constant in the weight and jumps exactly at an
  indicial root, by the multiplicity of that root** (`kerDim_eq_of_no_root`, `kerDim_jump`).
  This is the index-change formula of Lockhart–McOwen, in the model case where it is a theorem
  about counting rather than about analysis.

## The double root, honestly

The cross-section of a real end has a constant mode, `λ_0 = 0`, and there the two indicial roots
collide at `0`.  The exponentials `e^{±√λ_0 t}` then coincide and no longer span the solutions: the
second solution is `t`.  That is not swept under the rug — `inWeighted_linMode_iff` proves that `t`
is admissible under exactly the same condition `δ < 0 = -√λ_0` as the growing exponential would be,
so the counting below is correct at the double root as well, even though the reason is different.
The solution-level statement `exists_kernel_of_admissible` is stated for `0 < √λ_k`, where the
exponentials really do span.
-/

open MeasureTheory Set Real Filter
open scoped Topology

noncomputable section

namespace SteklovLean.CylindricalEnd

open SteklovLean.HalfLine (InWeighted)

/-- The spectral data of the cross-section of a cylindrical end: the eigenvalues of its Laplacian,
non-negative and accumulating only at `+∞`.  Everything below is a consequence of these two facts,
so nothing about the geometry of the cross-section is assumed beyond them. -/
structure CrossSection where
  /-- the eigenvalues of the cross-section, listed with multiplicity -/
  lam : ℕ → ℝ
  lam_nonneg : ∀ k, 0 ≤ lam k
  tendsto_lam : Tendsto lam atTop atTop

namespace CrossSection

variable (X : CrossSection)

/-! ## 1. The modes and their indicial roots -/

/-- the positive indicial root of mode `k`: the model there is `-u'' + λ_k u`, so the roots are
`±√λ_k` by `Indicial.model_exp_eq_zero_iff`. -/
def root (k : ℕ) : ℝ := √(X.lam k)

theorem root_nonneg (k : ℕ) : 0 ≤ X.root k := Real.sqrt_nonneg _

theorem root_sq (k : ℕ) : (X.root k) ^ 2 = X.lam k := Real.sq_sqrt (X.lam_nonneg k)

theorem tendsto_root : Tendsto X.root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp X.tendsto_lam

/-- the decaying mode `e^{-√λ_k t}` -/
def decayMode (k : ℕ) : ℝ → ℝ := fun t ↦ Real.exp (-(X.root k) * t)

/-- the growing mode `e^{+√λ_k t}` -/
def growMode (k : ℕ) : ℝ → ℝ := fun t ↦ Real.exp (X.root k * t)

theorem model_decayMode (k : ℕ) (t : ℝ) :
    Indicial.model (X.root k) (X.decayMode k) t = 0 :=
  (Indicial.model_exp_eq_zero_iff (-(X.root k)) (X.root k)).2 (by ring) t

theorem model_growMode (k : ℕ) (t : ℝ) :
    Indicial.model (X.root k) (X.growMode k) t = 0 :=
  (Indicial.model_exp_eq_zero_iff (X.root k) (X.root k)).2 rfl t

/-! ## 2. Which modes the weight admits -/

/-- **The weighted criterion for an exponential.**  `e^{at}` lies in the `δ`-weighted `L²` of the
end exactly when `δ < -a`; with `a = ∓√λ_k` this is the criterion for the decaying and the growing
mode. -/
theorem inWeighted_exp_iff (a δ : ℝ) :
    InWeighted δ (fun t ↦ Real.exp (a * t)) ↔ δ < -a := by
  have hcongr : (fun t ↦ (Real.exp (a * t)) ^ 2 * Real.exp (2 * δ * t))
      = fun t ↦ Real.exp ((2 * a + 2 * δ) * t) := by
    funext t
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [InWeighted, hcongr, HalfLine.integrableOn_exp_mul_Ioi_iff]
  constructor <;> intro h <;> linarith

theorem inWeighted_decayMode_iff (k : ℕ) (δ : ℝ) :
    InWeighted δ (X.decayMode k) ↔ δ < X.root k := by
  have h : X.decayMode k = fun t ↦ Real.exp (-(X.root k) * t) := rfl
  rw [h, inWeighted_exp_iff, neg_neg]

theorem inWeighted_growMode_iff (k : ℕ) (δ : ℝ) :
    InWeighted δ (X.growMode k) ↔ δ < -X.root k := by
  have h : X.growMode k = fun t ↦ Real.exp (X.root k * t) := rfl
  rw [h, inWeighted_exp_iff]

/-! ## 3. The double root at `λ = 0`

When `λ_k = 0` the two roots collide and the exponentials degenerate to the constant `1`; the
second solution of `-u'' = 0` is `t`.  It is admissible under the same condition `δ < 0`, so the
counting in §5 is not disturbed. -/

/-- the second solution at a double indicial root -/
def linMode : ℝ → ℝ := fun t ↦ t

theorem model_linMode (t : ℝ) : Indicial.model 0 linMode t = 0 := by
  have h1 : deriv linMode = fun _ : ℝ ↦ (1 : ℝ) := by
    funext s
    exact (hasDerivAt_id' (x := s)).deriv
  rw [Indicial.model, h1]
  simp

/-- for `0 ≤ u`, `u² ≤ 4 e^u`; the crude bound that makes `t` square-integrable against a
decaying weight -/
theorem sq_le_four_mul_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ 4 * Real.exp u := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp _
  have h3 : u / 2 * (u / 2) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
    mul_self_le_mul_self (by linarith) (by linarith)
  have h4 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4] at h3
  nlinarith

/-- **The second solution at a double root is admissible exactly when `δ < 0`** — the same
threshold `δ < -√λ` that governs the growing exponential at a simple root. -/
theorem inWeighted_linMode_iff (δ : ℝ) : InWeighted δ linMode ↔ δ < 0 := by
  have hfun : InWeighted δ linMode
      ↔ IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (2 * δ * t)) (Ioi 0) := Iff.rfl
  rw [hfun]
  constructor
  · intro hint
    by_contra hcon
    push Not at hcon
    have hsub : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (2 * δ * t)) (Ioi (1:ℝ)) :=
      hint.mono_set (Ioi_subset_Ioi zero_le_one)
    have hone : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioi (1:ℝ)) := by
      refine Integrable.mono' hsub (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (1:ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_one]
      have h0 : (0:ℝ) ≤ 2 * δ * t := by nlinarith
      have hexp : (1:ℝ) ≤ Real.exp (2 * δ * t) := by
        calc (1:ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (2 * δ * t) := Real.exp_le_exp.2 h0
      nlinarith
    rw [integrableOn_const_iff] at hone
    rcases hone with h1 | h2
    · simp at h1
    · rw [Real.volume_Ioi] at h2
      exact absurd h2 (by simp)
  · intro hδ
    have hexp : IntegrableOn (fun t ↦ Real.exp (δ * t)) (Ioi (0:ℝ)) :=
      (HalfLine.integrableOn_exp_mul_Ioi_iff δ).2 hδ
    have hdom : IntegrableOn (fun t ↦ (4 / δ ^ 2) * Real.exp (δ * t)) (Ioi (0:ℝ)) :=
      hexp.const_mul _
    refine Integrable.mono' hdom (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    have hδ2 : 0 < δ ^ 2 := by nlinarith
    have hpos : 0 < Real.exp (δ * t) := Real.exp_pos _
    have hu : 0 ≤ -δ * t := by nlinarith
    have hkey : (-δ * t) ^ 2 ≤ 4 * Real.exp (-δ * t) := sq_le_four_mul_exp hu
    have hsplit : Real.exp (2 * δ * t) = Real.exp (δ * t) * Real.exp (δ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit]
    have hbound : t ^ 2 * Real.exp (δ * t) ≤ 4 / δ ^ 2 := by
      have h1 : δ ^ 2 * (t ^ 2 * Real.exp (δ * t)) ≤ 4 := by
        have h2 : (-δ * t) ^ 2 * Real.exp (δ * t)
            ≤ 4 * (Real.exp (-δ * t) * Real.exp (δ * t)) := by
          nlinarith [hpos.le]
        rw [hprod, mul_one] at h2
        nlinarith
      rw [le_div_iff₀ hδ2]
      nlinarith
    nlinarith

/-! ## 4. The exceptional weights are discrete -/

/-- the **indicial roots of the end**: the weights at which some mode changes its admissibility.
Lockhart–McOwen's theorem is Fredholm *off* this set. -/
def indicialRoots : Set ℝ := {δ | ∃ k, δ = X.root k ∨ δ = -X.root k}

theorem finite_root_le (M : ℝ) : {k | X.root k ≤ M}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (X.tendsto_root.eventually_ge_atTop (M + 1))
  refine Set.Finite.subset (Set.finite_Iio N) ?_
  intro k hk
  by_contra hcon
  simp only [Set.mem_Iio, not_lt] at hcon
  have h1 := hN k hcon
  have h2 : X.root k ≤ M := hk
  linarith

/-- **Only finitely many exceptional weights in any bounded range.**  This is where `λ_k → ∞` is
spent, and it is the whole reason the exceptional set is discrete. -/
theorem finite_indicialRoots_inter (a b : ℝ) : (X.indicialRoots ∩ Icc a b).Finite := by
  set M := max |a| |b| with hM
  have hF : {k | X.root k ≤ M}.Finite := X.finite_root_le M
  refine Set.Finite.subset ((hF.image X.root).union (hF.image (fun k ↦ -X.root k))) ?_
  rintro δ ⟨⟨k, hk⟩, hδ⟩
  have habs : |δ| ≤ M := by
    rw [abs_le]
    constructor
    · have h1 : -|a| ≤ a := neg_abs_le a
      have h2 : |a| ≤ M := le_max_left _ _
      have h3 : a ≤ δ := hδ.1
      linarith
    · have h1 : b ≤ |b| := le_abs_self b
      have h2 : |b| ≤ M := le_max_right _ _
      have h3 : δ ≤ b := hδ.2
      linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 habs
  rcases hk with h | h
  · left
    refine ⟨k, ?_, h.symm⟩
    show X.root k ≤ M
    rw [← h]
    exact hhi
  · right
    refine ⟨k, ?_, h.symm⟩
    show X.root k ≤ M
    have h1 : X.root k = -δ := by rw [h, neg_neg]
    rw [h1]
    linarith

/-- **The exceptional set is closed**, hence its complement — the weights for which
Lockhart–McOwen gives a Fredholm operator — is open. -/
theorem isClosed_indicialRoots : IsClosed X.indicialRoots := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  set M := |x| + 1 with hM
  have hFin : (X.indicialRoots ∩ Icc (-M) M).Finite := X.finite_indicialRoots_inter _ _
  have hxnot : x ∉ X.indicialRoots ∩ Icc (-M) M := fun h ↦ hx h.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFin.isClosed.isOpen_compl x hxnot
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy
  have hy1 : dist y x < ε := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : |y - x| < 1 := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  have hyM : y ∈ Icc (-M) M := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy2
    constructor
    · have := neg_abs_le x
      simp only [hM]
      linarith
    · have := le_abs_self x
      simp only [hM]
      linarith
  intro hymem
  exact hball (Metric.mem_ball.2 hy1) ⟨hymem, hyM⟩

/-! ## 5. The cost of the model estimate, uniformly over the modes -/

/-- the constant of the weighted model estimate on mode `k`, namely `∫ e^{-√λ_k|r| + δr} dr`
computed in `Indicial.integral_kern`.

**This formula equals that integral only for `|δ| < √λ_k`** — which is exactly the hypothesis
`greenBound_eq_integral` demands.  Outside that window it is a JUNK value, and a misleading one:
for `√λ_k < |δ|` the denominator is negative and the formula returns a NEGATIVE number, while at
`√λ_k = |δ|` the denominator is `0` and Lean's `x / 0 = 0` returns `0`.  So the expression is at
its cheapest exactly at the weights where the true cost is `+∞`.  Never read `greenBound` as a
cost without first knowing `|δ| < X.root k`. -/
def greenBound (δ : ℝ) (k : ℕ) : ℝ := 2 * X.root k / ((X.root k) ^ 2 - δ ^ 2)

theorem greenBound_eq_integral (δ : ℝ) (k : ℕ) (h : |δ| < X.root k) :
    ∫ r, Indicial.kern (X.root k) δ r = X.greenBound δ k :=
  Indicial.integral_kern _ _ h

/-- **The model constant gets smaller as the mode grows.**  This is arithmetic about the constants
`greenBound`, and that is all it is: it is the input one would need in order to assemble the
mode-by-mode inverses into a single bounded operator on the end, but no such assembly is carried
out in this file — there is no operator here, only its cost.  (Note also that for large `k` the
hypothesis `|δ| < √λ_k` of `greenBound_eq_integral` does hold, since `√λ_k → ∞`, so along the tail
the constants really are the integrals they are meant to be.) -/
theorem tendsto_greenBound (δ : ℝ) : Tendsto (X.greenBound δ) atTop (𝓝 0) := by
  have hev : ∀ᶠ k in atTop, max 1 (2 * |δ| + 1) ≤ X.root k :=
    X.tendsto_root.eventually_ge_atTop _
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (4:ℝ))).div_atTop X.tendsto_root)
  · filter_upwards [hev] with k hk
    have h1 : (1:ℝ) ≤ X.root k := le_trans (le_max_left _ _) hk
    have h2 : 2 * |δ| + 1 ≤ X.root k := le_trans (le_max_right _ _) hk
    have hδ : |δ| < X.root k := by linarith [abs_nonneg δ]
    have hsq : δ ^ 2 < (X.root k) ^ 2 := by
      have := sq_lt_sq' (by linarith [neg_abs_le δ, abs_nonneg δ] : -X.root k < δ)
        (lt_of_le_of_lt (le_abs_self δ) hδ)
      linarith
    have hpos : 0 < (X.root k) ^ 2 - δ ^ 2 := by linarith
    show (0:ℝ) ≤ 2 * X.root k / ((X.root k) ^ 2 - δ ^ 2)
    exact div_nonneg (by linarith [X.root_nonneg k]) hpos.le
  · filter_upwards [hev] with k hk
    have h1 : (1:ℝ) ≤ X.root k := le_trans (le_max_left _ _) hk
    have h2 : 2 * |δ| + 1 ≤ X.root k := le_trans (le_max_right _ _) hk
    have hδ : |δ| < X.root k := by linarith [abs_nonneg δ]
    have hδ2 : δ ^ 2 ≤ |δ| ^ 2 := by rw [sq_abs]
    have hhalf : (X.root k) ^ 2 / 2 ≤ (X.root k) ^ 2 - δ ^ 2 := by
      nlinarith [abs_nonneg δ]
    have hpos : 0 < (X.root k) ^ 2 - δ ^ 2 := by nlinarith [abs_nonneg δ]
    rw [greenBound, div_le_div_iff₀ hpos (by linarith)]
    nlinarith

/-- **A single constant serves every mode.**  One number bounds all the model constants
`greenBound δ k` at once — stated only on the modes where `greenBound` is the genuine cost, i.e.
where `|δ| < √λ_k`, since off that window it is the junk value documented at `greenBound`.

Again: this is arithmetic about constants, not a statement about operators.  Assembling the
mode-by-mode inverses into a bounded operator on the end is the step this uniform bound would
feed; that step is not carried out here. -/
theorem exists_uniform_greenBound (δ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ k, |δ| < X.root k → X.greenBound δ k ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((X.tendsto_greenBound δ).eventually_lt_const (by norm_num : (0:ℝ) < 1))
  have h1 : BddAbove (X.greenBound δ '' Set.Iio N) := ((Set.finite_Iio N).image _).bddAbove
  have h2 : BddAbove (X.greenBound δ '' Set.Ici N) := by
    refine ⟨1, ?_⟩
    rintro y ⟨k, hk, rfl⟩
    exact (hN k hk).le
  have hrange : Set.range (X.greenBound δ)
      = X.greenBound δ '' Set.Iio N ∪ X.greenBound δ '' Set.Ici N := by
    rw [← Set.image_union, Set.Iio_union_Ici, Set.image_univ]
  obtain ⟨C, hC⟩ : BddAbove (Set.range (X.greenBound δ)) := by
    rw [hrange]; exact h1.union h2
  exact ⟨max C 0, le_max_right _ _,
    fun k _ ↦ le_trans (hC ⟨k, rfl⟩) (le_max_left _ _)⟩

/-! ## 6. The kernel of the model, and how it jumps -/

/-- the modes whose *growing* solution the weight still admits: on those the model on the end has
a kernel, as `HalfLine.kernel_nontrivial` shows in the case of one mode with `√λ = 1` -/
def admissible (δ : ℝ) : Set ℕ := {k | X.root k < -δ}

theorem finite_admissible (δ : ℝ) : (X.admissible δ).Finite :=
  (X.finite_root_le (-δ)).subset fun k hk ↦ show X.root k ≤ -δ from le_of_lt hk

/-- the dimension the kernel of the model on the end gains from the growing solutions -/
def kerDim (δ : ℝ) : ℕ := (X.admissible δ).ncard

/-- **A non-negative weight admits no growing mode.**  This is why the analysis of the paper needs
negative weights on the ends at all. -/
theorem admissible_eq_empty {δ : ℝ} (hδ : 0 ≤ δ) : X.admissible δ = ∅ := by
  ext k
  simp only [admissible, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  linarith [X.root_nonneg k]

theorem admissible_subset {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : X.admissible δ₂ ⊆ X.admissible δ₁ := by
  intro k hk
  have : X.root k < -δ₂ := hk
  exact lt_of_lt_of_le this (by linarith)

/-- **The chosen growing-mode count does not change between two indicial roots.**  This is local
constancy for `kerDim`, not a Fredholm-index theorem: no operator, cokernel, or full indicial
multiplicity is modeled here. -/
theorem admissible_eq_of_no_root {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂)
    (hno : ∀ δ ∈ Icc δ₁ δ₂, δ ∉ X.indicialRoots) :
    X.admissible δ₁ = X.admissible δ₂ := by
  refine Set.Subset.antisymm ?_ (X.admissible_subset h)
  intro k hk
  have hk' : X.root k < -δ₁ := hk
  by_contra hcon
  have hcon' : -δ₂ ≤ X.root k := not_lt.1 hcon
  refine hno (-X.root k) ⟨by linarith, by linarith⟩ ⟨k, Or.inr rfl⟩

theorem kerDim_eq_of_no_root {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂)
    (hno : ∀ δ ∈ Icc δ₁ δ₂, δ ∉ X.indicialRoots) :
    X.kerDim δ₁ = X.kerDim δ₂ := by
  rw [kerDim, kerDim, X.admissible_eq_of_no_root h hno]

/-- the multiplicity of the indicial root `δ₀`: how many modes have `√λ_k = -δ₀` -/
def multiplicity (δ₀ : ℝ) : Set ℕ := {k | X.root k = -δ₀}

theorem finite_multiplicity (δ₀ : ℝ) : (X.multiplicity δ₀).Finite :=
  (X.finite_root_le (-δ₀)).subset fun k hk ↦ show X.root k ≤ -δ₀ from le_of_eq hk

theorem disjoint_admissible_multiplicity {δ₀ δ₂ : ℝ} (h : δ₀ < δ₂) :
    Disjoint (X.admissible δ₂) (X.multiplicity δ₀) := by
  rw [Set.disjoint_left]
  intro k hk hk'
  have h1 : X.root k < -δ₂ := hk
  have h2 : X.root k = -δ₀ := hk'
  linarith

/-- **Crossing one indicial root.**  Below the root the admissible set is what it was above,
together with exactly the modes sitting at that root. -/
theorem admissible_eq_union {δ₁ δ₀ δ₂ : ℝ} (h₁ : δ₁ < δ₀) (h₂ : δ₀ < δ₂)
    (hno : ∀ δ ∈ Icc δ₁ δ₂, δ ≠ δ₀ → δ ∉ X.indicialRoots) :
    X.admissible δ₁ = X.admissible δ₂ ∪ X.multiplicity δ₀ := by
  refine Set.Subset.antisymm ?_ ?_
  · intro k hk
    have hk' : X.root k < -δ₁ := hk
    by_cases hc : X.root k < -δ₂
    · exact Or.inl hc
    · have hc' : -δ₂ ≤ X.root k := not_lt.1 hc
      have hmem : -X.root k ∈ Icc δ₁ δ₂ := ⟨by linarith, by linarith⟩
      by_cases heq : -X.root k = δ₀
      · exact Or.inr (by simp only [multiplicity, Set.mem_ofPred_eq, ← heq, neg_neg])
      · exact absurd (⟨k, Or.inr rfl⟩ : -X.root k ∈ X.indicialRoots) (hno _ hmem heq)
  · rintro k (hk | hk)
    · exact X.admissible_subset h₁.le (X.admissible_subset h₂.le hk)
    · have : X.root k = -δ₀ := hk
      show X.root k < -δ₁
      rw [this]
      linarith

/-- **The growing-mode-count jump, in the model case.**  Crossing an indicial root changes
`kerDim` by the number of chosen growing modes at that root.  This is not the
Lockhart–McOwen Fredholm index formula: it contains neither a cokernel nor the full algebraic
multiplicity of the indicial family. -/
theorem kerDim_jump {δ₁ δ₀ δ₂ : ℝ} (h₁ : δ₁ < δ₀) (h₂ : δ₀ < δ₂)
    (hno : ∀ δ ∈ Icc δ₁ δ₂, δ ≠ δ₀ → δ ∉ X.indicialRoots) :
    X.kerDim δ₁ = X.kerDim δ₂ + (X.multiplicity δ₀).ncard := by
  rw [kerDim, kerDim, X.admissible_eq_union h₁ h₂ hno]
  exact Set.ncard_union_eq (X.disjoint_admissible_multiplicity h₂) (X.finite_admissible δ₂)
    (X.finite_multiplicity δ₀)

/-! ## 7. The kernel is genuinely there

The counting above is vindicated by an explicit solution: on an admissible mode with a simple root
the model on the end really does have a solution vanishing at the boundary and lying in the
weighted space, namely `sinh(√λ_k t)`. -/

/-- `e^{√λ_k t} - e^{-√λ_k t}`, the solution of the model on mode `k` vanishing at the boundary -/
def hyp (k : ℕ) : ℝ → ℝ := fun t ↦ Real.exp (X.root k * t) - Real.exp (-(X.root k) * t)

/-- its derivative -/
def hypDeriv (k : ℕ) : ℝ → ℝ :=
  fun t ↦ X.root k * Real.exp (X.root k * t) + X.root k * Real.exp (-(X.root k) * t)

theorem hasDerivAt_hyp (k : ℕ) (t : ℝ) : HasDerivAt (X.hyp k) (X.hypDeriv k t) t := by
  have h := (Indicial.hasDerivAt_exp_mul (X.root k) t).sub
    (Indicial.hasDerivAt_exp_mul (-(X.root k)) t)
  refine h.congr_deriv ?_
  rw [hypDeriv]
  ring

theorem deriv_hyp (k : ℕ) : deriv (X.hyp k) = X.hypDeriv k :=
  funext fun t ↦ (X.hasDerivAt_hyp k t).deriv

theorem hasDerivAt_hypDeriv (k : ℕ) (t : ℝ) :
    HasDerivAt (X.hypDeriv k) ((X.root k) ^ 2 * X.hyp k t) t := by
  have h := ((Indicial.hasDerivAt_exp_mul (X.root k) t).const_mul (X.root k)).add
    ((Indicial.hasDerivAt_exp_mul (-(X.root k)) t).const_mul (X.root k))
  refine h.congr_deriv ?_
  rw [hyp]
  ring

theorem model_hyp (k : ℕ) (t : ℝ) : Indicial.model (X.root k) (X.hyp k) t = 0 := by
  rw [Indicial.model, X.deriv_hyp, (X.hasDerivAt_hypDeriv k t).deriv]
  ring

theorem hyp_zero (k : ℕ) : X.hyp k 0 = 0 := by
  simp [hyp]

theorem hyp_ne_zero {k : ℕ} (hk : 0 < X.root k) : X.hyp k ≠ 0 := by
  intro hcon
  have h := congrFun hcon 1
  rw [hyp] at h
  simp only [mul_one, Pi.zero_apply] at h
  have : Real.exp (-(X.root k)) < Real.exp (X.root k) := by
    rw [Real.exp_lt_exp]
    linarith
  linarith

/-- **The counting is not vacuous.**  On an admissible mode with a simple indicial root the model
on the end has a nonzero solution with zero boundary value inside the weighted space — the
situation that on a compact manifold cannot occur, and that forces the normalisation of the
paper. -/
theorem exists_kernel_of_admissible {k : ℕ} (hk : 0 < X.root k) {δ : ℝ} (hδ : δ < -X.root k) :
    ∃ u : ℝ → ℝ, (∀ t, Indicial.model (X.root k) u t = 0) ∧ u 0 = 0 ∧ u ≠ 0 ∧ InWeighted δ u := by
  refine ⟨X.hyp k, X.model_hyp k, X.hyp_zero k, X.hyp_ne_zero hk, ?_⟩
  have hgrow : InWeighted δ (X.growMode k) := (X.inWeighted_growMode_iff k δ).2 hδ
  have hdecay : InWeighted δ (X.decayMode k) := (X.inWeighted_decayMode_iff k δ).2 (by linarith)
  have hneg : InWeighted δ (fun t ↦ (-1 : ℝ) * X.decayMode k t) := hdecay.smul
  have hsum : InWeighted δ (fun t ↦ X.growMode k t + (-1 : ℝ) * X.decayMode k t) :=
    HalfLine.InWeighted.add (by fun_prop [growMode]) (by fun_prop [decayMode]) hgrow hneg
  refine HalfLine.inWeighted_congr (fun t ↦ ?_) hsum
  rw [hyp, growMode, decayMode]
  ring

/-! ## 8. Why the Dirichlet-to-Neumann operator of the end is `diag(√λ_k)`

The half cylinder of `SteklovLean.HalfCylinder` is built on the claim that the harmonic extension
of the `k`-th boundary mode is `e^{-√λ_k t}` and that its normal derivative at the boundary is
`√λ_k` times its value.  Both halves of that are proved here: the general solution of the model on
a mode is a combination of the two exponentials, the weight selects the decaying one, and its
normal derivative is read off. -/

/-- `u` solves the model equation of a mode: `-u'' + c²u = 0` -/
def Solves (c : ℝ) (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ ∀ t, deriv (deriv u) t = c ^ 2 * u t

theorem solves_iff_model {c : ℝ} {u : ℝ → ℝ} (h1 : Differentiable ℝ u)
    (h2 : Differentiable ℝ (deriv u)) :
    Solves c u ↔ ∀ t, Indicial.model c u t = 0 := by
  refine ⟨fun hu t ↦ ?_, fun h ↦ ⟨h1, h2, fun t ↦ ?_⟩⟩
  · rw [Indicial.model, hu.2.2 t]
    ring
  · have := h t
    rw [Indicial.model] at this
    linarith

/-- **The general solution on a mode**, in a form free of division: nothing is assumed, the pair
`(u' + cu, u' - cu)` is integrated explicitly. -/
theorem two_mul_eq_comb {c : ℝ} {u : ℝ → ℝ} (hu : Solves c u) (t : ℝ) :
    2 * c * u t = (deriv u 0 + c * u 0) * Real.exp (c * t)
      - (deriv u 0 - c * u 0) * Real.exp (-c * t) := by
  obtain ⟨hu1, hu2, hode⟩ := hu
  have hd1 : ∀ t, HasDerivAt u (deriv u t) t := fun t ↦ (hu1 t).hasDerivAt
  have hd2 : ∀ t, HasDerivAt (deriv u) (c ^ 2 * u t) t := by
    intro t
    have h := (hu2 t).hasDerivAt
    rwa [hode t] at h
  have hv : ∀ s, HasDerivAt (fun r ↦ (deriv u r + c * u r) * Real.exp (-c * r)) 0 s := by
    intro s
    have h3 := Indicial.hasDerivAt_exp_mul (-c) s
    have h4 := ((hd2 s).add ((hd1 s).const_mul c)).mul h3
    have hzero : (c ^ 2 * u s + c * deriv u s) * Real.exp (-c * s)
        + (deriv u + fun y ↦ c * u y) s * (-c * Real.exp (-c * s)) = 0 := by
      simp only [Pi.add_apply]
      ring
    rwa [hzero] at h4
  have hw : ∀ s, HasDerivAt (fun r ↦ (deriv u r - c * u r) * Real.exp (c * r)) 0 s := by
    intro s
    have h3 := Indicial.hasDerivAt_exp_mul c s
    have h4 := ((hd2 s).sub ((hd1 s).const_mul c)).mul h3
    have hzero : (c ^ 2 * u s - c * deriv u s) * Real.exp (c * s)
        + (deriv u - fun y ↦ c * u y) s * (c * Real.exp (c * s)) = 0 := by
      simp only [Pi.sub_apply]
      ring
    rwa [hzero] at h4
  have hvconst : (deriv u t + c * u t) * Real.exp (-c * t)
      = (deriv u 0 + c * u 0) * Real.exp (-c * 0) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hv s).differentiableAt) (fun s ↦ (hv s).deriv) t 0
  have hwconst : (deriv u t - c * u t) * Real.exp (c * t)
      = (deriv u 0 - c * u 0) * Real.exp (c * 0) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hvconst hwconst
  have hexp : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have e1 : deriv u t + c * u t = (deriv u 0 + c * u 0) * Real.exp (c * t) := by
    have h := congrArg (fun x : ℝ ↦ x * Real.exp (c * t)) hvconst
    rw [mul_assoc, hexp, mul_one] at h
    linarith
  have e2 : deriv u t - c * u t = (deriv u 0 - c * u 0) * Real.exp (-c * t) := by
    have h := congrArg (fun x : ℝ ↦ x * Real.exp (-c * t)) hwconst
    rw [mul_assoc, mul_comm (Real.exp (c * t)), hexp, mul_one] at h
    linarith
  linarith

/-- **The weight selects the decaying solution.**  For `-c < δ < c` a solution on the mode that
lies in the weighted space is determined by its boundary value. -/
theorem unique_solution {c δ : ℝ} (hc : 0 < c) (h1 : -c < δ) (h2 : δ < c) {u : ℝ → ℝ}
    (hu : Solves c u) (hmem : InWeighted δ u) :
    ∀ t, u t = u 0 * Real.exp (-c * t) := by
  have h2c : (2:ℝ) * c ≠ 0 := ne_of_gt (by linarith)
  have hcont : Continuous u := hu.1.continuous
  have hcomb := two_mul_eq_comb hu
  have hP : deriv u 0 + c * u 0 = 0 := by
    by_contra hne
    have hdecay : InWeighted δ (fun t ↦ Real.exp (-c * t)) :=
      (inWeighted_exp_iff _ _).2 (by linarith)
    have h3 : InWeighted δ (fun t ↦ (deriv u 0 - c * u 0) * Real.exp (-c * t)) := hdecay.smul
    have h4 : InWeighted δ (fun t ↦ 2 * c * u t) := hmem.smul
    have h5 : InWeighted δ (fun t ↦ 2 * c * u t + (deriv u 0 - c * u 0) * Real.exp (-c * t)) :=
      HalfLine.InWeighted.add (continuous_const.mul hcont) (by fun_prop) h4 h3
    have h6 : InWeighted δ (fun t ↦ (deriv u 0 + c * u 0)⁻¹ *
        (2 * c * u t + (deriv u 0 - c * u 0) * Real.exp (-c * t))) := h5.smul
    have hgrow : InWeighted δ (fun t ↦ Real.exp (c * t)) := by
      refine HalfLine.inWeighted_congr (fun t ↦ ?_) h6
      rw [hcomb t]
      field_simp
      ring
    rw [inWeighted_exp_iff] at hgrow
    linarith
  intro t
  have h := hcomb t
  have hd : deriv u 0 = -(c * u 0) := by linarith
  rw [hd] at h
  have key : 2 * c * u t = 2 * c * (u 0 * Real.exp (-c * t)) := by
    rw [h]
    ring
  exact mul_left_cancel₀ h2c key

/-- **The Dirichlet-to-Neumann eigenvalue of a mode is its indicial root.**  The inward normal
derivative at the boundary of the admissible extension is `√λ_k` times the boundary value; this is
why the Dirichlet-to-Neumann operator of the half cylinder is `diag(√λ_k)`. -/
theorem dtn_of_solves {c δ : ℝ} (hc : 0 < c) (h1 : -c < δ) (h2 : δ < c) {u : ℝ → ℝ}
    (hu : Solves c u) (hmem : InWeighted δ u) : -deriv u 0 = c * u 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ t, u t = a * Real.exp (-c * t) :=
    ⟨u 0, unique_solution hc h1 h2 hu hmem⟩
  have h0 : u 0 = a := by
    rw [ha 0]
    simp
  have hfun : u = fun t ↦ a * Real.exp (-c * t) := funext ha
  have hd : HasDerivAt u (a * (-c * Real.exp (-c * 0))) 0 := by
    rw [hfun]
    exact (Indicial.hasDerivAt_exp_mul (-c) 0).const_mul a
  have hderiv : deriv u 0 = a * (-c * Real.exp (-c * 0)) := hd.deriv
  rw [hderiv, h0]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- the decaying mode really does solve the model equation of its mode -/
theorem solves_decayMode (X : CrossSection) (k : ℕ) : Solves (X.root k) (X.decayMode k) := by
  have hdiff : Differentiable ℝ (X.decayMode k) := by
    have : X.decayMode k = fun t ↦ Real.exp (-(X.root k) * t) := rfl
    rw [this]
    fun_prop
  have hderiv : deriv (X.decayMode k) = fun t ↦ -(X.root k) * Real.exp (-(X.root k) * t) :=
    Indicial.deriv_exp_mul _
  refine ⟨hdiff, ?_, fun t ↦ ?_⟩
  · rw [hderiv]
    fun_prop
  · rw [hderiv]
    have h := (Indicial.hasDerivAt_exp_mul (-(X.root k)) t).const_mul (-(X.root k))
    rw [h.deriv]
    have : X.decayMode k t = Real.exp (-(X.root k) * t) := rfl
    rw [this]
    ring

/-- and its Dirichlet-to-Neumann eigenvalue is `√λ_k` -/
theorem dtn_decayMode (X : CrossSection) (k : ℕ) :
    -deriv (X.decayMode k) 0 = X.root k * X.decayMode k 0 := by
  have hderiv : deriv (X.decayMode k) = fun t ↦ -(X.root k) * Real.exp (-(X.root k) * t) :=
    Indicial.deriv_exp_mul _
  have h0 : X.decayMode k 0 = 1 := by
    show Real.exp (-(X.root k) * 0) = 1
    simp
  rw [hderiv, h0]
  simp

end CrossSection

end SteklovLean.CylindricalEnd

section AxiomCheck
open SteklovLean.CylindricalEnd.CrossSection
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.finite_indicialRoots_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.finite_indicialRoots_inter
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.isClosed_indicialRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.isClosed_indicialRoots
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.tendsto_greenBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.tendsto_greenBound
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.exists_uniform_greenBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.exists_uniform_greenBound
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.kerDim_eq_of_no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.kerDim_eq_of_no_root
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.kerDim_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.kerDim_jump
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.inWeighted_linMode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.inWeighted_linMode_iff
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.exists_kernel_of_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.exists_kernel_of_admissible
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.unique_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.unique_solution
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.dtn_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.dtn_of_solves
/-- info: 'SteklovLean.CylindricalEnd.CrossSection.dtn_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylindricalEnd.CrossSection.dtn_decayMode
end AxiomCheck
