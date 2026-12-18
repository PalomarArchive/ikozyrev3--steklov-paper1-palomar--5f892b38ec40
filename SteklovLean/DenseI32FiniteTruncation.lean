module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.GeometricCompactCollarDecomposition
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# Density of the `H^{3/2}` boundary core in the `H¹` carrier `V` (`dense_i32`)

This module closes `dense_i32 : Dense (Set.range (i32 : B32 κ → V1 κ))`, the last analytic input
needed to assemble a **literal** `Paper1Input.Paper1CompactCollarLowerBoundInput` term on the
genuine boundary carrier, and then assembles that term consuming the already-landed geometric
decomposition (`geo_core_decomp`, `geo_core_nonneg`, `geo_bddBelow`).

## The construction

`i32 : B32 κ →L[ℝ] V1 κ` is the coefficient-preserving inclusion
`ConjugateSymmetricFiniteHs κ (3/2) → ConjugateSymmetricFiniteHs κ 1` (`i32_apply_coeff`).  Its
range therefore consists of exactly those `H¹` elements whose coefficient sequence is *also* an
`H^{3/2}` element.  Every `H¹` element `u` is approximated in `H¹` norm by its **finite-frequency
truncation** `truncCS u N`, whose coefficients agree with `u` on the symmetric frequency box
`|n| ≤ N` and vanish outside it.  Such a truncation is finitely supported, hence lies in *every*
Sobolev order (in particular `H^{3/2}`), and is conjugate-symmetric because the box is symmetric and
`u` is; so it is genuinely `i32 (truncCS u N)`.  The `H¹` distance
`‖u - i32 (truncCS u N)‖² = ∑_{|n|>N} ⟨n⟩² |u_p|²` is the tail of the summable Fourier–Sobolev
energy, which tends to `0`; this is the honest density, not a finite-support-only witness.

## What is and is not established

This gives `dense_i32` on the actual boundary carrier and the literal
`Paper1CompactCollarLowerBoundInput` term `geoCompactCollarInput`, whose `C0`/`bddBelow` projections
are the geometric constant `‖geoR‖` and the exact global lower bound.  It does **not** touch the
parametrix rows or claim `geoS1` is the DtN operator of a curved minimal surface; only the
algebraic first-order split and this density are proved.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate BigOperators Topology

noncomputable section

namespace SteklovLean.DenseI32FiniteTruncation

open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.BoundaryCircle.IntrinsicH1
open SteklovLean.Paper1Input
open SteklovLean.GeometricCompactCollarDecomposition

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-! ## 1. Single-frequency modes and their coefficients -/

/-- The single-atom `L²` class at Sobolev order `s`, supported at the frequency `p` with value `1`. -/
def singletonMode (s : ℝ) (p : κ × ℤ) : FiniteHs κ s :=
  indicatorConstLp 2 (measurableSet_singleton p) (finiteHsMeasure_singleton_ne_top p) (1 : ℂ)

theorem singletonMode_coeff (s : ℝ) (p q : κ × ℤ) :
    (singletonMode (κ := κ) s p) q = if q = p then (1 : ℂ) else 0 := by
  refine finiteHs_ae_eq_pointwise_functions (s := s)
    (f := fun x => (singletonMode (κ := κ) s p) x)
    (g := fun x => if x = p then (1 : ℂ) else 0) ?_ q
  filter_upwards [indicatorConstLp_coeFn (μ := finiteHsMeasure κ s) (p := (2 : ℝ≥0∞))
    (hs := measurableSet_singleton p) (hμs := finiteHsMeasure_singleton_ne_top p)
    (c := (1 : ℂ))] with x hx
  simp only [singletonMode]
  rw [hx]
  simp [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]

/-- The coefficient of a scalar multiple is the scalar times the coefficient. -/
theorem smul_coeff {s : ℝ} (c : ℂ) (f : FiniteHs κ s) (q : κ × ℤ) :
    (c • f) q = c * f q := by
  have h := finiteHs_ae_eq_pointwise_functions (s := s) (Lp.coeFn_smul c f) q
  rw [h, Pi.smul_apply, smul_eq_mul]

/-! ## 2. The symmetric frequency box and finite-frequency truncation -/

/-- The symmetric frequency box `κ × {|n| ≤ N}`. -/
def boxSet (N : ℕ) : Finset (κ × ℤ) :=
  Finset.univ ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem mem_boxSet (N : ℕ) (q : κ × ℤ) :
    q ∈ boxSet (κ := κ) N ↔ q.2 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp [boxSet, Finset.mem_product]

/-- The frequency box is symmetric under `n ↦ -n`. -/
theorem boxSet_symm (N : ℕ) (q : κ × ℤ) :
    ((q.1, -q.2) ∈ boxSet (κ := κ) N) ↔ (q ∈ boxSet (κ := κ) N) := by
  rw [mem_boxSet, mem_boxSet, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The finite-frequency truncation of an `H¹` element to the box `|n| ≤ N`, built as a finite sum
of single-frequency modes at Sobolev order `3/2`. -/
def truncLp (u : FiniteHs κ 1) (N : ℕ) : FiniteHs κ (3 / 2 : ℝ) :=
  ∑ p ∈ boxSet N, (u p) • singletonMode (3 / 2 : ℝ) p

theorem truncLp_coeff (u : FiniteHs κ 1) (N : ℕ) (q : κ × ℤ) :
    (truncLp u N) q = if q ∈ boxSet (κ := κ) N then u q else 0 := by
  have h1 : (truncLp u N) q
      = ∑ p ∈ boxSet N, ((u p) • singletonMode (3 / 2 : ℝ) p) q := by
    rw [← finiteHsEvalCLM_apply (s := (3 / 2 : ℝ)) q (truncLp u N), truncLp, map_sum]
    exact Finset.sum_congr rfl (fun p _ => finiteHsEvalCLM_apply q _)
  rw [h1]
  have h2 : ∀ p : κ × ℤ, ((u p) • singletonMode (3 / 2 : ℝ) p) q
      = if q = p then u p else 0 := by
    intro p
    rw [smul_coeff, singletonMode_coeff]
    by_cases hqp : q = p <;> simp [hqp]
  rw [Finset.sum_congr rfl (fun p _ => h2 p), Finset.sum_ite_eq]

/-- The truncation is conjugate-symmetric, hence a genuine `H^{3/2}` real Fourier datum. -/
theorem truncLp_mem_conjSymm (u : V1 κ) (N : ℕ) :
    truncLp u.1 N ∈ conjugateSymmetricSubmodule (κ := κ) (s := (3 / 2 : ℝ)) := by
  intro q
  rw [truncLp_coeff, truncLp_coeff]
  by_cases hq : q ∈ boxSet (κ := κ) N
  · rw [if_pos ((boxSet_symm N q).mpr hq), if_pos hq]
    exact u.2 q
  · rw [if_neg (fun h => hq ((boxSet_symm N q).mp h)), if_neg hq, map_zero]

/-- The finite-frequency truncation as an element of the `H^{3/2}` boundary core `B32`. -/
def truncCS (u : V1 κ) (N : ℕ) : B32 κ :=
  ⟨truncLp u.1 N, truncLp_mem_conjSymm u N⟩

theorem truncCS_coeff (u : V1 κ) (N : ℕ) (q : κ × ℤ) :
    (truncCS u N).1 q = if q ∈ boxSet (κ := κ) N then u.1 q else 0 :=
  truncLp_coeff u.1 N q

/-! ## 3. The distance to the truncation is the Fourier–Sobolev tail -/

/-- Coefficientwise subtraction on the conjugate-symmetric carrier. -/
theorem csf_coeff_sub {s : ℝ} (f g : ConjugateSymmetricFiniteHs κ s) (q : κ × ℤ) :
    (f - g).1 q = f.1 q - g.1 q := by
  have h : ((f - g).1 : κ × ℤ → ℂ) = (f.1 - g.1 : FiniteHs κ s) := rfl
  rw [h]
  exact finiteHs_ae_eq_pointwise_functions (s := s) (Lp.coeFn_sub f.1 g.1) q

/-- The `H¹` Fourier–Sobolev energy density of `u`. -/
def tailWeight (u : V1 κ) (q : κ × ℤ) : ℝ :=
  (1 + (q.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖u.1 q‖ ^ 2

theorem summable_tailWeight (u : V1 κ) : Summable (tailWeight u) :=
  summable_finiteHs_weight (s := (1 : ℝ)) u.1

/-- **The truncation error is the Fourier–Sobolev tail energy outside the box.** -/
theorem norm_sub_truncCS_sq (u : V1 κ) (N : ℕ) :
    ‖u - i32 (truncCS u N)‖ ^ 2
      = ∑' q : ↑((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ, tailWeight u q := by
  rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  rw [tsum_subtype ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ (tailWeight u)]
  refine tsum_congr (fun q => ?_)
  have hcoe : (u - i32 (truncCS u N)).1 q
      = u.1 q - (if q ∈ boxSet (κ := κ) N then u.1 q else 0) := by
    rw [csf_coeff_sub]
    congr 1
    rw [i32_apply_coeff, truncCS_coeff]
  rw [hcoe, Set.indicator_apply]
  by_cases hq : q ∈ boxSet (κ := κ) N
  · simp only [if_pos hq, sub_self, norm_zero]
    have : q ∉ ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ := by
      simp [hq]
    rw [if_neg this]; ring
  · simp only [if_neg hq, sub_zero]
    have : q ∈ ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ := by
      simp [hq]
    rw [if_pos this, tailWeight]

/-! ## 4. Density of the `H^{3/2}` core -/

/-- **`dense_i32`: the `H^{3/2}` boundary core is dense in the `H¹` carrier `V`.** -/
theorem dense_i32 : Dense (Set.range (i32 : B32 κ → V1 κ)) := by
  rw [show Dense (Set.range (i32 : B32 κ → V1 κ))
      = DenseRange (i32 : B32 κ → V1 κ) from rfl, Metric.denseRange_iff]
  intro u r hr
  have hsum := summable_tailWeight u
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  obtain ⟨F0, hF0⟩ := (Metric.tendsto_atTop.1 hsum.hasSum) (r ^ 2) hr2
  -- choose the box large enough to contain `F0`
  set N : ℕ := F0.sup (fun q => (q.2).natAbs) with hN
  have hsubset : F0 ⊆ boxSet (κ := κ) N := by
    intro q hq
    rw [mem_boxSet, Finset.mem_Icc]
    have hle : (q.2).natAbs ≤ N := Finset.le_sup (f := fun q => (q.2).natAbs) hq
    omega
  have hdist := hF0 (boxSet (κ := κ) N) hsubset
  -- the tail equals `S - (partial sum over the box)`
  have hsplit := hsum.sum_add_tsum_compl (s := boxSet (κ := κ) N)
  refine ⟨truncCS u N, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u - i32 (truncCS u N)‖ ^ 2 < r ^ 2 := by
    rw [norm_sub_truncCS_sq]
    have heq : (∑' q : ↑((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ, tailWeight u q)
        = (∑' q, tailWeight u q) - ∑ q ∈ boxSet (κ := κ) N, tailWeight u q := by
      rw [← hsplit]; ring
    rw [heq]
    rw [Real.dist_eq] at hdist
    have : (∑' q, tailWeight u q) - ∑ q ∈ boxSet (κ := κ) N, tailWeight u q
        ≤ |(∑ q ∈ boxSet (κ := κ) N, tailWeight u q) - (∑' q, tailWeight u q)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  nlinarith [norm_nonneg (u - i32 (truncCS u N)), hsq, hr]

/-! ## 5. The literal geometric compact-collar lower-bound input -/

/-- **The literal `Paper1CompactCollarLowerBoundInput` on the genuine boundary carrier.**  All six
data fields are the constructed geometric maps; the two analytic obligations are the landed geometric
theorems, and `dense_i32` is the density proved above. -/
def geoCompactCollarInput : Paper1CompactCollarLowerBoundInput (BoundaryL2 κ) (V1 κ) (B32 κ) where
  emb := emb
  S1 := geoS1
  i32 := i32
  dense_i32 := dense_i32
  Sc := geoSc
  R := geoR
  core_decomp := geo_core_decomp
  core_nonneg := geo_core_nonneg

@[simp] theorem geoCompactCollarInput_C0 :
    (geoCompactCollarInput (κ := κ)).C0 = ‖geoR (κ := κ)‖ := rfl

/-- The input's exact global lower bound is the geometric bound `-‖geoR‖ ‖emb u‖² ≤ ⟨geoS1 u, emb u⟩`
for **every** `u ∈ H¹`, with no carried nonnegativity or remainder hypothesis. -/
theorem geoCompactCollarInput_bddBelow (u : V1 κ) :
    -(geoCompactCollarInput (κ := κ)).C0 * ‖emb u‖ ^ 2 ≤ inner ℝ (geoS1 u) (emb u) :=
  (geoCompactCollarInput (κ := κ)).bddBelow u

end SteklovLean.DenseI32FiniteTruncation

section AxiomCheck

/-- info: 'SteklovLean.DenseI32FiniteTruncation.dense_i32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseI32FiniteTruncation.dense_i32

/-- info: 'SteklovLean.DenseI32FiniteTruncation.geoCompactCollarInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseI32FiniteTruncation.geoCompactCollarInput

/-- info: 'SteklovLean.DenseI32FiniteTruncation.geoCompactCollarInput_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseI32FiniteTruncation.geoCompactCollarInput_bddBelow

end AxiomCheck
