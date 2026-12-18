module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.BoundaryCircle
public import SteklovLean.Paper1Input
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

/-!
# The `H^(3/2) → H^(1/2)` boundary inclusion

This file closes the algebraic/model reduction for `Paper1AnalyticInput.j32`.  The circle spaces
are the Fourier coefficient spaces defined in `BoundaryCircle`; the map below is Mathlib's
canonical `Lp` map for a dominated measure, so it keeps the coefficient function itself (almost
everywhere) and changes only the measure used for its norm.  The finite-component version is the
same construction on `κ × ℤ`.

The final bridge is deliberately conditional: explicit continuous linear equivalences from the
actual boundary spaces `B32` and `B12` to this finite Fourier model produce exactly the field
`B32 →L[ℝ] B12`.  Supplying those equivalences is the remaining intrinsic Sobolev/parametrisation
claim; this file does not assert it for a geometric boundary.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section
set_option maxHeartbeats 0

namespace SteklovLean.BoundaryCircle

/-! ## The coefficient-preserving inclusions -/

/-- The Fourier weight for a finite disjoint union of circles, indexed by `κ`. -/
def finiteJapDensity (κ : Type*) (s : ℝ) : κ × ℤ → ENNReal :=
  fun p ↦ ENNReal.ofReal ((1 + (p.2 : ℝ) ^ 2) ^ s)

/-- The weighted counting measure for the finite-component Fourier model. -/
def finiteHsMeasure (κ : Type*) (s : ℝ) [MeasurableSpace κ] : Measure (κ × ℤ) :=
  Measure.count.withDensity (finiteJapDensity κ s)

/-- `H^s` on an explicit finite union of round circles, in Fourier coefficients. -/
abbrev FiniteHs (κ : Type*) (s : ℝ) [MeasurableSpace κ] :=
  Lp ℂ 2 (finiteHsMeasure κ s)

theorem finiteHsMeasure_mono {κ : Type*} {s t : ℝ} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (h : s ≤ t) : finiteHsMeasure κ s ≤ finiteHsMeasure κ t := by
  apply withDensity_mono
  filter_upwards [] with p
  simp only [finiteJapDensity]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ((p.2 : ℝ))]) h)

/-- The canonical coefficient-preserving inclusion `H^t(S¹) → H^s(S¹)` for `s ≤ t`. -/
noncomputable def hsInclusion {s t : ℝ} (h : s ≤ t) : Hs t →L[ℝ] Hs s :=
  MeasureTheory.Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := (2 : ℝ≥0∞)) (c := 1)
    (by simp) (by simpa using hsMeasure_mono h)

/-- The one-circle inclusion does not reweight coefficients: it is the same function almost
everywhere for the lower Sobolev measure. -/
theorem coeFn_hsInclusion_ae {s t : ℝ} (h : s ≤ t) (f : Hs t) :
    hsInclusion h f =ᵐ[hsMeasure s] f := by
  exact MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := (2 : ℝ≥0∞))
    (c := 1) (by simp) (by simpa using hsMeasure_mono h) f

/-- The finite-component coefficient-preserving inclusion `H^t → H^s`. -/
noncomputable def finiteHsInclusion {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) : FiniteHs κ t →L[ℝ] FiniteHs κ s :=
  MeasureTheory.Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := (2 : ℝ≥0∞)) (c := 1)
    (by simp) (by simpa using finiteHsMeasure_mono h)

/-- The finite-component inclusion preserves every Fourier coefficient function almost everywhere.
In particular, no extra Fourier multiplier is hidden in the Sobolev inclusion. -/
theorem coeFn_finiteHsInclusion_ae {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) (f : FiniteHs κ t) :
    finiteHsInclusion h f =ᵐ[finiteHsMeasure κ s] f := by
  exact MeasureTheory.Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := (2 : ℝ≥0∞))
    (c := 1) (by simp) (by simpa using finiteHsMeasure_mono h) f

/-! ## Real Fourier data -/

/-- Every atom of the weighted counting measure is nonzero.  This lets us turn an almost-everywhere
equality of coefficient representatives into a pointwise equality, so the real Fourier symmetry
can be stated on the actual `Lp` class rather than on an arbitrary representative. -/
theorem finiteHsMeasure_singleton_ne_zero {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {s : ℝ} (p : κ × ℤ) :
    finiteHsMeasure κ s {p} ≠ 0 := by
  rw [finiteHsMeasure, withDensity_apply _ (measurableSet_singleton p)]
  rw [lintegral_singleton]
  simp only [finiteJapDensity, Measure.count_singleton, mul_one]
  rw [ENNReal.ofReal_ne_zero_iff]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- On this countable atomic Fourier model, almost-everywhere equality is pointwise equality. -/
theorem finiteHs_ae_eq_pointwise {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] {s : ℝ}
    {f g : FiniteHs κ s} (h : f =ᵐ[finiteHsMeasure κ s] g) (p : κ × ℤ) :
    f p = g p := by
  have hzero : finiteHsMeasure κ s {x | f x ≠ g x} = 0 := by
    simpa only [Set.compl_ofPred] using (mem_ae_iff.mp h)
  by_contra hne
  have hsub : ({p} : Set (κ × ℤ)) ⊆ {x | f x ≠ g x} := by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hne
  exact (finiteHsMeasure_singleton_ne_zero p)
    (measure_mono_null hsub hzero)

theorem finiteHs_ae_eq_pointwise_functions {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {s : ℝ}
    {f g : κ × ℤ → ℂ} (h : f =ᵐ[finiteHsMeasure κ s] g) (p : κ × ℤ) :
    f p = g p := by
  have hzero : finiteHsMeasure κ s {x | f x ≠ g x} = 0 := by
    simpa only [Set.compl_ofPred] using (mem_ae_iff.mp h)
  by_contra hne
  have hsub : ({p} : Set (κ × ℤ)) ⊆ {x | f x ≠ g x} := by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hne
  exact (finiteHsMeasure_singleton_ne_zero p)
    (measure_mono_null hsub hzero)

/-- The coefficient-preserving inclusion is pointwise the identity, not merely an abstract
operator between two unrelated `Lp` spaces. -/
theorem finiteHsInclusion_apply {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) (f : FiniteHs κ t) (p : κ × ℤ) :
    finiteHsInclusion h f p = f p := by
  exact (ae_iff_of_countable.mp (coeFn_finiteHsInclusion_ae h f)) p
    (finiteHsMeasure_singleton_ne_zero p)

/-- The old full-complex-space design cannot make every coefficient sequence real-valued. -/
def conjugateSymmetricCoeff {κ : Type*} (f : κ × ℤ → ℂ) : Prop :=
  ∀ p, f (p.1, -p.2) = conj (f p)

theorem not_forall_conjugateSymmetricCoeff {κ : Type*} [Nonempty κ] :
    ¬ (∀ f : κ × ℤ → ℂ, conjugateSymmetricCoeff f) := by
  classical
  intro hall
  let k : κ := Classical.choice ‹Nonempty κ›
  let p : κ × ℤ := (k, 1)
  let f : κ × ℤ → ℂ := fun q => if q = p then 1 else 0
  have h := hall f p
  have hne : (p.1, -p.2) ≠ p := by
    intro heq
    have : (-p.2 : ℤ) = p.2 := congrArg Prod.snd heq
    simp [p] at this
  simp [f, hne, p] at h

/-- Conjugate symmetry of the complex Fourier coefficients of a real-valued boundary function. -/
def conjugateSymmetric {κ : Type*} [MeasurableSpace κ] {s : ℝ}
    (f : FiniteHs κ s) : Prop :=
  ∀ p : κ × ℤ, f (p.1, -p.2) = conj (f p)

/-! The real Fourier boundary data form a real-linear submodule of the complex coefficient model.
The property is stated almost everywhere so it is invariant under the `Lp` quotient. -/
def conjugateSymmetricSubmodule {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] {s : ℝ} :
    Submodule ℝ (FiniteHs κ s) where
  carrier := {f | conjugateSymmetric f}
  zero_mem' := by
    change conjugateSymmetric (0 : FiniteHs κ s)
    simp only [conjugateSymmetric]
    intro p
    have hz := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
        (μ := finiteHsMeasure κ s)) p
    have hz_neg := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
        (μ := finiteHsMeasure κ s)) (p.1, -p.2)
    rw [hz_neg, hz]
    simp
  add_mem' := by
    intro f g hf hg
    change conjugateSymmetric (f + g)
    simp only [conjugateSymmetric]
    intro p
    have hadd_neg := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_add f g) (p.1, -p.2)
    have hadd := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_add f g) p
    rw [hadd_neg, hadd]
    simpa only [Pi.add_apply, map_add] using congrArg₂ (· + ·) (hf p) (hg p)
  smul_mem' := by
    intro r f hf
    change conjugateSymmetric (r • f)
    simp only [conjugateSymmetric]
    intro p
    have hsmul_neg := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_smul r f) (p.1, -p.2)
    have hsmul := finiteHs_ae_eq_pointwise_functions
      (s := s) (Lp.coeFn_smul r f) p
    rw [hsmul_neg, hsmul]
    simpa only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal] using
      congrArg (fun z : ℂ => (r : ℂ) * z) (hf p)

/-! The real-valued Fourier carrier at regularity `s`; unlike the old design this is a genuine
subtype of a symmetry submodule, not an abbreviation for the full complex `Lp` space. -/
abbrev ConjugateSymmetricFiniteHs (κ : Type*) (s : ℝ) [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] :=
  conjugateSymmetricSubmodule (κ := κ) (s := s)

/-! ## Explicit real Fourier modes

The following modes make the infinite-dimensionality of the real Fourier carrier completely
explicit.  Each mode is an actual `Lp` class supported at one component and the two frequencies
`±(n+1)`, rather than a formal coefficient function. -/

/-- The two-frequency support of the `n`-th real Fourier mode at component `k0`. -/
def paper1FourierModeSet {κ : Type*} (k0 : κ) (n : ℕ) : Set (κ × ℤ) :=
  {(k0, ((n + 1 : ℕ) : ℤ)), (k0, -((n + 1 : ℕ) : ℤ))}

theorem paper1FourierModeSet_measurable {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (k0 : κ) (n : ℕ) :
    MeasurableSet (paper1FourierModeSet k0 n) := by
  exact (measurableSet_singleton _).insert _

/-- The actual `L²` class of the two-frequency mode. -/
noncomputable def paper1FourierModeLp {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (k0 : κ) (n : ℕ) : FiniteHs κ 0 :=
  indicatorConstLp (μ := finiteHsMeasure κ 0) (2 : ℝ≥0∞)
    (paper1FourierModeSet_measurable k0 n) (by
      rw [finiteHsMeasure, withDensity_apply _ (paper1FourierModeSet_measurable k0 n)]
      simp [finiteJapDensity, paper1FourierModeSet]) (1 : ℂ)

theorem paper1FourierModeLp_apply {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (k0 : κ) (n : ℕ) (p : κ × ℤ) :
    paper1FourierModeLp k0 n p =
      if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0 := by
  refine finiteHs_ae_eq_pointwise_functions (s := (0 : ℝ))
    (f := paper1FourierModeLp k0 n)
    (g := fun q => if q = (k0, ((n + 1 : ℕ) : ℤ)) ∨
      q = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0) ?_ p
  have hindicator := (indicatorConstLp_coeFn (μ := finiteHsMeasure κ 0)
      (p := (2 : ℝ≥0∞)) (s := paper1FourierModeSet k0 n)
      (hs := paper1FourierModeSet_measurable k0 n) (hμs := by
        rw [finiteHsMeasure, withDensity_apply _ (paper1FourierModeSet_measurable k0 n)]
        simp [finiteJapDensity, paper1FourierModeSet]) (c := (1 : ℂ)))
  simpa only [paper1FourierModeLp] using hindicator.trans (by
    filter_upwards [] with q
    simp [paper1FourierModeSet, Set.indicator_apply])

/-- The two-frequency `L²` class is conjugate-symmetric, hence is a real Fourier mode. -/
noncomputable def paper1FourierMode {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (k0 : κ) (n : ℕ) : ConjugateSymmetricFiniteHs κ 0 :=
  ⟨paper1FourierModeLp k0 n, by
    change conjugateSymmetric (paper1FourierModeLp k0 n)
    intro p
    rw [paper1FourierModeLp_apply, paper1FourierModeLp_apply]
    have hcond :
        ((p.1, -p.2) = (k0, ((n + 1 : ℕ) : ℤ)) ∨
          (p.1, -p.2) = (k0, -((n + 1 : ℕ) : ℤ))) ↔
        (p = (k0, ((n + 1 : ℕ) : ℤ)) ∨
          p = (k0, -((n + 1 : ℕ) : ℤ))) := by
      constructor
      · intro h
        rcases h with h | h
        · right
          have h₁ : p.1 = k0 := congrArg Prod.fst h
          have h₂ : p.2 = -((n + 1 : ℕ) : ℤ) := by
            simpa using congrArg Neg.neg (congrArg Prod.snd h)
          exact Prod.ext h₁ h₂
        · left
          have h₁ : p.1 = k0 := congrArg Prod.fst h
          have h₂ : p.2 = ((n + 1 : ℕ) : ℤ) := by
            simpa using congrArg Neg.neg (congrArg Prod.snd h)
          exact Prod.ext h₁ h₂
      · intro h
        rcases h with h | h
        · right
          subst p
          simp
        · left
          subst p
          simp
    change (if (p.1, -p.2) = (k0, ((n + 1 : ℕ) : ℤ)) ∨
        (p.1, -p.2) = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0) =
      conj (if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨
        p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0)
    simp only [hcond]
    split <;> simp
  ⟩

theorem paper1FourierModeLp_apply_positive {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (k0 : κ) (i j : ℕ) :
    paper1FourierModeLp k0 j (k0, ((i + 1 : ℕ) : ℤ)) = if j = i then 1 else 0 := by
  rw [paper1FourierModeLp_apply]
  have hz : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  by_cases hji : j = i
  · subst j
    simp
  have hpos : (k0, ((i + 1 : ℕ) : ℤ)) ≠ (k0, ((j + 1 : ℕ) : ℤ)) := by
    intro h
    have h' : ((i + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    have : (i + 1 : ℕ) = j + 1 := by exact_mod_cast h'
    omega
  have hneg : (k0, ((i + 1 : ℕ) : ℤ)) ≠ (k0, -((j + 1 : ℕ) : ℤ)) := by
    intro h
    have h' : ((i + 1 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    omega
  have hcond : ¬ ((k0, ((i + 1 : ℕ) : ℤ)) = (k0, ((j + 1 : ℕ) : ℤ)) ∨
      (k0, ((i + 1 : ℕ) : ℤ)) = (k0, -((j + 1 : ℕ) : ℤ))) := by
    intro h
    rcases h with h | h
    · exact hpos h
    · exact hneg h
  rw [if_neg hcond, if_neg hji]

theorem paper1FourierModes_linearIndependent_lp {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] (k0 : κ) :
    LinearIndependent ℝ (fun n : ℕ => paper1FourierModeLp k0 n) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hsum_ae :
      (fun x : κ × ℤ => ∑ j ∈ s, (g j • paper1FourierModeLp k0 j) x) =ᵐ[
        finiteHsMeasure κ 0] (0 : κ × ℤ → ℂ) := by
    have hcoe := Lp.coeFn_fun_finsetSum s
      (fun j : ℕ => g j • paper1FourierModeLp k0 j)
    have hzero := Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
      (μ := finiteHsMeasure κ 0)
    have heq :
        (⇑(∑ j ∈ s, g j • paper1FourierModeLp k0 j) : κ × ℤ → ℂ) =ᵐ[
          finiteHsMeasure κ 0] (⇑(0 : FiniteHs κ 0)) := by
      rw [hsum]
    exact hcoe.symm.trans (heq.trans hzero)
  have hcoeff :
      (∑ j ∈ s, (g j : ℂ) * paper1FourierModeLp k0 j
        (k0, ((i + 1 : ℕ) : ℤ))) = 0 := by
    have hp := finiteHs_ae_eq_pointwise_functions hsum_ae (k0, ((i + 1 : ℕ) : ℤ))
    have hp' :
        (∑ j ∈ s, (g j • paper1FourierModeLp k0 j)
          (k0, ((i + 1 : ℕ) : ℤ))) = 0 := by
      simpa using hp
    convert hp' using 1
    apply Finset.sum_congr rfl
    intro j hj
    have hsmul := finiteHs_ae_eq_pointwise_functions
      (Lp.coeFn_smul (g j) (paper1FourierModeLp k0 j))
      (k0, ((i + 1 : ℕ) : ℤ))
    simpa only [Pi.smul_apply, Complex.real_smul] using hsmul.symm
  rw [show (∑ j ∈ s, (g j : ℂ) * paper1FourierModeLp k0 j
      (k0, ((i + 1 : ℕ) : ℤ))) = (g i : ℂ) from by
        rw [Finset.sum_eq_single i]
        · rw [paper1FourierModeLp_apply_positive]
          simp
        · intro j hj hji
          rw [paper1FourierModeLp_apply_positive]
          simp [hji]
        · intro hnis
          exact (hnis hi).elim] at hcoeff
  exact_mod_cast hcoeff

theorem paper1FourierModes_linearIndependent {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] (k0 : κ) :
    LinearIndependent ℝ (fun n : ℕ => paper1FourierMode k0 n) := by
  apply LinearIndependent.of_comp
    ((conjugateSymmetricSubmodule (κ := κ) (s := (0 : ℝ))).subtype)
  change LinearIndependent ℝ (fun n : ℕ => paper1FourierModeLp k0 n)
  exact paper1FourierModes_linearIndependent_lp k0

theorem conjugateSymmetricFiniteHs_not_finiteDimensional {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    ¬ FiniteDimensional ℝ (ConjugateSymmetricFiniteHs κ 0) := by
  intro hfinite
  let k0 : κ := Classical.choice ‹Nonempty κ›
  have hli := paper1FourierModes_linearIndependent k0
  have hcard := hli.lt_aleph0_of_finiteDimensional
  simpa using hcard

/-! ## General-`s` real Fourier modes and infinite-dimensionality of the `s = 3/2` carrier

The mode machinery above is stated only at `s = 0`.  The Paper 1 boundary interface, however,
identifies the source space `B32` with `ConjugateSymmetricFiniteHs κ (3/2)`, and nothing above
shows *that* carrier is nonzero.  Formally, the `j32` field is therefore consistent with `B32`
being the zero space.  The following develops the identical two-frequency mode at an **arbitrary**
real regularity `s` and proves that every `ConjugateSymmetricFiniteHs κ s` (with `κ` nonempty) is
`Nontrivial` and infinite-dimensional.  Specialising to `s = 3/2` closes that vacuity gap: the
boundary source space really is an infinite-dimensional real space, not `{0}`.

The atom weight `finiteJapDensity κ s p = ofReal ((1 + p.2²)^s)` is finite for every real `s`, so
the two-atom mode set has finite measure and the `indicatorConstLp` class exists at any `s`; no
constraint on `s` is imposed. -/

/-- The value of the weighted measure on a single Fourier atom, at arbitrary regularity `s`. -/
theorem finiteHsMeasure_singleton {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {s : ℝ} (p : κ × ℤ) :
    finiteHsMeasure κ s {p} = ENNReal.ofReal ((1 + (p.2 : ℝ) ^ 2) ^ s) := by
  rw [finiteHsMeasure, withDensity_apply _ (measurableSet_singleton p), lintegral_singleton]
  simp [finiteJapDensity]

/-- The two-atom mode set has finite weighted measure at every real regularity `s`. -/
theorem paper1FourierModeSet_measure_ne_top {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {s : ℝ} (k0 : κ) (n : ℕ) :
    finiteHsMeasure κ s (paper1FourierModeSet k0 n) ≠ ⊤ := by
  have hle : finiteHsMeasure κ s (paper1FourierModeSet k0 n)
      ≤ finiteHsMeasure κ s {(k0, ((n + 1 : ℕ) : ℤ))}
        + finiteHsMeasure κ s {(k0, -((n + 1 : ℕ) : ℤ))} := by
    rw [paper1FourierModeSet, Set.insert_eq]
    exact measure_union_le _ _
  refine ne_top_of_le_ne_top ?_ hle
  rw [finiteHsMeasure_singleton, finiteHsMeasure_singleton]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- The actual `L²` class of the two-frequency mode at regularity `s`. -/
noncomputable def paper1FourierModeLpAt {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (s : ℝ) (k0 : κ) (n : ℕ) : FiniteHs κ s :=
  indicatorConstLp (μ := finiteHsMeasure κ s) (2 : ℝ≥0∞)
    (paper1FourierModeSet_measurable k0 n)
    (paper1FourierModeSet_measure_ne_top k0 n) (1 : ℂ)

theorem paper1FourierModeLpAt_apply {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (s : ℝ) (k0 : κ) (n : ℕ) (p : κ × ℤ) :
    paper1FourierModeLpAt s k0 n p =
      if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0 := by
  refine finiteHs_ae_eq_pointwise_functions (s := s)
    (f := paper1FourierModeLpAt s k0 n)
    (g := fun q => if q = (k0, ((n + 1 : ℕ) : ℤ)) ∨
      q = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0) ?_ p
  have hindicator := (indicatorConstLp_coeFn (μ := finiteHsMeasure κ s)
      (p := (2 : ℝ≥0∞)) (s := paper1FourierModeSet k0 n)
      (hs := paper1FourierModeSet_measurable k0 n)
      (hμs := paper1FourierModeSet_measure_ne_top k0 n) (c := (1 : ℂ)))
  simpa only [paper1FourierModeLpAt] using hindicator.trans (by
    filter_upwards [] with q
    simp [paper1FourierModeSet, Set.indicator_apply])

theorem paper1FourierModeLpAt_apply_positive {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (s : ℝ) (k0 : κ) (i j : ℕ) :
    paper1FourierModeLpAt s k0 j (k0, ((i + 1 : ℕ) : ℤ)) = if j = i then 1 else 0 := by
  rw [paper1FourierModeLpAt_apply]
  have hz : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  by_cases hji : j = i
  · subst j
    simp
  have hpos : (k0, ((i + 1 : ℕ) : ℤ)) ≠ (k0, ((j + 1 : ℕ) : ℤ)) := by
    intro h
    have h' : ((i + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    have : (i + 1 : ℕ) = j + 1 := by exact_mod_cast h'
    omega
  have hneg : (k0, ((i + 1 : ℕ) : ℤ)) ≠ (k0, -((j + 1 : ℕ) : ℤ)) := by
    intro h
    have h' : ((i + 1 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    omega
  have hcond : ¬ ((k0, ((i + 1 : ℕ) : ℤ)) = (k0, ((j + 1 : ℕ) : ℤ)) ∨
      (k0, ((i + 1 : ℕ) : ℤ)) = (k0, -((j + 1 : ℕ) : ℤ))) := by
    intro h
    rcases h with h | h
    · exact hpos h
    · exact hneg h
  rw [if_neg hcond, if_neg hji]

theorem paper1FourierModesAt_linearIndependent_lp {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] (s : ℝ) (k0 : κ) :
    LinearIndependent ℝ (fun n : ℕ => paper1FourierModeLpAt s k0 n) := by
  rw [linearIndependent_iff']
  intro fs g hsum i hi
  have hsum_ae :
      (fun x : κ × ℤ => ∑ j ∈ fs, (g j • paper1FourierModeLpAt s k0 j) x) =ᵐ[
        finiteHsMeasure κ s] (0 : κ × ℤ → ℂ) := by
    have hcoe := Lp.coeFn_fun_finsetSum fs
      (fun j : ℕ => g j • paper1FourierModeLpAt s k0 j)
    have hzero := Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
      (μ := finiteHsMeasure κ s)
    have heq :
        (⇑(∑ j ∈ fs, g j • paper1FourierModeLpAt s k0 j) : κ × ℤ → ℂ) =ᵐ[
          finiteHsMeasure κ s] (⇑(0 : FiniteHs κ s)) := by
      rw [hsum]
    exact hcoe.symm.trans (heq.trans hzero)
  have hcoeff :
      (∑ j ∈ fs, (g j : ℂ) * paper1FourierModeLpAt s k0 j
        (k0, ((i + 1 : ℕ) : ℤ))) = 0 := by
    have hp := finiteHs_ae_eq_pointwise_functions hsum_ae (k0, ((i + 1 : ℕ) : ℤ))
    have hp' :
        (∑ j ∈ fs, (g j • paper1FourierModeLpAt s k0 j)
          (k0, ((i + 1 : ℕ) : ℤ))) = 0 := by
      simpa using hp
    convert hp' using 1
    apply Finset.sum_congr rfl
    intro j hj
    have hsmul := finiteHs_ae_eq_pointwise_functions
      (Lp.coeFn_smul (g j) (paper1FourierModeLpAt s k0 j))
      (k0, ((i + 1 : ℕ) : ℤ))
    simpa only [Pi.smul_apply, Complex.real_smul] using hsmul.symm
  rw [show (∑ j ∈ fs, (g j : ℂ) * paper1FourierModeLpAt s k0 j
      (k0, ((i + 1 : ℕ) : ℤ))) = (g i : ℂ) from by
        rw [Finset.sum_eq_single i]
        · rw [paper1FourierModeLpAt_apply_positive]
          simp
        · intro j hj hji
          rw [paper1FourierModeLpAt_apply_positive]
          simp [hji]
        · intro hnis
          exact (hnis hi).elim] at hcoeff
  exact_mod_cast hcoeff

/-- The two-frequency `L²` class at regularity `s` is conjugate-symmetric, hence a real mode. -/
noncomputable def paper1FourierModeAt {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (s : ℝ) (k0 : κ) (n : ℕ) : ConjugateSymmetricFiniteHs κ s :=
  ⟨paper1FourierModeLpAt s k0 n, by
    change conjugateSymmetric (paper1FourierModeLpAt s k0 n)
    intro p
    rw [paper1FourierModeLpAt_apply, paper1FourierModeLpAt_apply]
    have hcond :
        ((p.1, -p.2) = (k0, ((n + 1 : ℕ) : ℤ)) ∨
          (p.1, -p.2) = (k0, -((n + 1 : ℕ) : ℤ))) ↔
        (p = (k0, ((n + 1 : ℕ) : ℤ)) ∨
          p = (k0, -((n + 1 : ℕ) : ℤ))) := by
      constructor
      · intro h
        rcases h with h | h
        · right
          have h₁ : p.1 = k0 := congrArg Prod.fst h
          have h₂ : p.2 = -((n + 1 : ℕ) : ℤ) := by
            simpa using congrArg Neg.neg (congrArg Prod.snd h)
          exact Prod.ext h₁ h₂
        · left
          have h₁ : p.1 = k0 := congrArg Prod.fst h
          have h₂ : p.2 = ((n + 1 : ℕ) : ℤ) := by
            simpa using congrArg Neg.neg (congrArg Prod.snd h)
          exact Prod.ext h₁ h₂
      · intro h
        rcases h with h | h
        · right
          subst p
          simp
        · left
          subst p
          simp
    change (if (p.1, -p.2) = (k0, ((n + 1 : ℕ) : ℤ)) ∨
        (p.1, -p.2) = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0) =
      conj (if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨
        p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0)
    simp only [hcond]
    split <;> simp
  ⟩

theorem paper1FourierModesAt_linearIndependent {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] (s : ℝ) (k0 : κ) :
    LinearIndependent ℝ (fun n : ℕ => paper1FourierModeAt s k0 n) := by
  apply LinearIndependent.of_comp
    ((conjugateSymmetricSubmodule (κ := κ) (s := s)).subtype)
  change LinearIndependent ℝ (fun n : ℕ => paper1FourierModeLpAt s k0 n)
  exact paper1FourierModesAt_linearIndependent_lp s k0

/-- Infinite-dimensionality of the real Fourier carrier at **every** regularity `s`. -/
theorem conjugateSymmetricFiniteHsAt_not_finiteDimensional {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] (s : ℝ) :
    ¬ FiniteDimensional ℝ (ConjugateSymmetricFiniteHs κ s) := by
  intro hfinite
  let k0 : κ := Classical.choice ‹Nonempty κ›
  have hli := paper1FourierModesAt_linearIndependent s k0
  have hcard := hli.lt_aleph0_of_finiteDimensional
  simp at hcard

/-- The real Fourier carrier at every regularity `s` is nonzero: the mode at `k0` with frequency
`±1` has coefficient `1` at `(k0, 1)`, hence differs from `0`. -/
theorem conjugateSymmetricFiniteHsAt_nontrivial {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] (s : ℝ) :
    Nontrivial (ConjugateSymmetricFiniteHs κ s) := by
  classical
  let k0 : κ := Classical.choice ‹Nonempty κ›
  refine nontrivial_of_ne (paper1FourierModeAt s k0 0) 0 ?_
  intro h
  have h1 : (paper1FourierModeAt s k0 0).1 = (0 : ConjugateSymmetricFiniteHs κ s).1 :=
    congrArg Subtype.val h
  rw [Submodule.coe_zero] at h1
  -- `(paper1FourierModeAt s k0 0).1` is definitionally `paper1FourierModeLpAt s k0 0`.
  have h1' : paper1FourierModeLpAt s k0 0 = (0 : FiniteHs κ s) := h1
  have hval : paper1FourierModeLpAt s k0 0 (k0, ((0 + 1 : ℕ) : ℤ)) = (1 : ℂ) := by
    simpa using paper1FourierModeLpAt_apply_positive s k0 0 0
  have hzero : (0 : FiniteHs κ s) (k0, ((0 + 1 : ℕ) : ℤ)) = (0 : ℂ) :=
    finiteHs_ae_eq_pointwise_functions (s := s)
      (Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞)) (μ := finiteHsMeasure κ s)) _
  have hpt := congrArg (fun f : FiniteHs κ s => f (k0, ((0 + 1 : ℕ) : ℤ))) h1'
  rw [hval, hzero] at hpt
  exact one_ne_zero hpt

/-! ### Specialisation to the `s = 3/2` boundary source space `B32` -/

/-- The `H^{3/2}` boundary source carrier is nonzero. -/
theorem conjugateSymmetricFiniteHs_threeHalves_nontrivial {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    Nontrivial (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ)) :=
  conjugateSymmetricFiniteHsAt_nontrivial (3 / 2 : ℝ)

/-- The `H^{3/2}` boundary source carrier is infinite-dimensional. -/
theorem conjugateSymmetricFiniteHs_threeHalves_not_finiteDimensional {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    ¬ FiniteDimensional ℝ (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ)) :=
  conjugateSymmetricFiniteHsAt_not_finiteDimensional (3 / 2 : ℝ)

/-! The inclusion preserves the conjugate-symmetric real Fourier carrier. -/
theorem conjugateSymmetricFiniteHsInclusion_mem {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) (f : ConjugateSymmetricFiniteHs κ t) :
    finiteHsInclusion h f.1 ∈ ConjugateSymmetricFiniteHs κ s := by
  change conjugateSymmetric (finiteHsInclusion h f.1)
  simp only [conjugateSymmetric]
  intro p
  rw [finiteHsInclusion_apply h f.1 (p.1, -p.2),
    finiteHsInclusion_apply h f.1 p]
  exact f.2 p

/-! The coefficient-preserving inclusion between the genuine real carriers. -/
noncomputable def conjugateSymmetricFiniteHsInclusion {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) :
    ConjugateSymmetricFiniteHs κ t →L[ℝ] ConjugateSymmetricFiniteHs κ s :=
  ((finiteHsInclusion h).comp (conjugateSymmetricSubmodule (κ := κ) (s := t)).subtypeL).codRestrict _ (by
    intro f
    exact conjugateSymmetricFiniteHsInclusion_mem h f)

theorem conjugateSymmetricFiniteHsInclusion_apply {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) (f : ConjugateSymmetricFiniteHs κ t) :
    (conjugateSymmetricFiniteHsInclusion h f).1 = finiteHsInclusion h f.1 := rfl

theorem conjugateSymmetricFiniteHsInclusion_apply_coeff {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) (f : ConjugateSymmetricFiniteHs κ t) (p : κ × ℤ) :
    (conjugateSymmetricFiniteHsInclusion h f).1 p = f.1 p := by
  change finiteHsInclusion h f.1 p = f.1 p
  exact finiteHsInclusion_apply h f.1 p

theorem conjugateSymmetricFiniteHsInclusion_injective {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    {s t : ℝ} (h : s ≤ t) :
    Function.Injective (conjugateSymmetricFiniteHsInclusion (κ := κ) h) := by
  intro f g hfg
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  have hpoint := congrArg (fun z : ConjugateSymmetricFiniteHs κ s => z.1 p) hfg
  have hf := conjugateSymmetricFiniteHsInclusion_apply_coeff h f p
  have hg := conjugateSymmetricFiniteHsInclusion_apply_coeff h g p
  exact hf.symm.trans (hpoint.trans hg)

/-! The two lower-regularity inclusions used by the Paper 1 boundary interface. -/
noncomputable def conjugateSymmetricFiniteHsHalfToZero {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ] :
    ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ) →L[ℝ]
      ConjugateSymmetricFiniteHs κ 0 :=
  conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (0 : ℝ)) (t := (1 / 2 : ℝ))
    (by norm_num)

theorem conjugateSymmetricFiniteHsHalfToZero_apply {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (f : ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ)) :
    (conjugateSymmetricFiniteHsHalfToZero f).1 =
      finiteHsInclusion (κ := κ) (s := (0 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) f.1 :=
  conjugateSymmetricFiniteHsInclusion_apply (by norm_num) f

theorem conjugateSymmetricFiniteHsHalfToZero_apply_coeff {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    (f : ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ)) (p : κ × ℤ) :
    (conjugateSymmetricFiniteHsHalfToZero f).1 p = f.1 p :=
  conjugateSymmetricFiniteHsInclusion_apply_coeff (by norm_num) f p


/-! ## The Paper 1 reduction -/

/-- Explicit model identifications needed to transport the boundary Sobolev inclusion to the
abstract spaces occurring in `Paper1AnalyticInput`.  These are hypotheses about the intrinsic
boundary Sobolev scale, not a claim that the paper's geometric boundary has already been
identified with the Fourier model. -/
structure FourierBoundarySobolevEquivalences
    (B32 B12 V H κ : Type*)
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ] where
  b32 : B32 ≃L[ℝ] ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ)
  v1 : V ≃L[ℝ] ConjugateSymmetricFiniteHs κ (1 : ℝ)
  b12 : B12 ≃L[ℝ] ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ)
  h0 : H ≃L[ℝ] ConjugateSymmetricFiniteHs κ 0

/-! A concrete package witness for the repaired carrier choices.  It uses identity equivalences,
so its existence does not depend on arbitrary equivalences to the old full complex model. -/
noncomputable def canonicalFourierBoundarySobolevEquivalences (κ : Type*)
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    FourierBoundarySobolevEquivalences
      (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 : ℝ))
      (ConjugateSymmetricFiniteHs κ 0) κ :=
  { b32 := ContinuousLinearEquiv.refl ℝ _
    v1 := ContinuousLinearEquiv.refl ℝ _
    b12 := ContinuousLinearEquiv.refl ℝ _
    h0 := ContinuousLinearEquiv.refl ℝ _ }

theorem canonicalFourierBoundarySobolevEquivalences_exists (κ : Type*)
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    Nonempty (FourierBoundarySobolevEquivalences
      (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 : ℝ))
      (ConjugateSymmetricFiniteHs κ 0) κ) :=
  ⟨canonicalFourierBoundarySobolevEquivalences κ⟩

/-- The abstract `H` space is infinite-dimensional whenever its supplied Fourier equivalence has a
nonempty component index.  This bridge derives the conclusion from the explicit Fourier modes;
it does not accept `H_infinite` as an input. -/
theorem paper1_H_infinite_of_fourier_equivalences
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ¬ FiniteDimensional ℝ H := by
  intro hfinite
  letI : FiniteDimensional ℝ H := hfinite
  exact conjugateSymmetricFiniteHs_not_finiteDimensional
    (h.h0.toLinearEquiv.finiteDimensional)

/-- Nonvacuity witness for the abstract bridge: in the canonical identity package the abstract
`H` is the same explicit nonempty real Fourier carrier. -/
theorem canonicalFourierBoundarySobolevEquivalences_H_infinite (κ : Type*)
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    ¬ FiniteDimensional ℝ (ConjugateSymmetricFiniteHs κ 0) :=
  paper1_H_infinite_of_fourier_equivalences
    (canonicalFourierBoundarySobolevEquivalences κ)

/-- Bridge: in any Fourier-equivalence package, the abstract source space `B32` is
infinite-dimensional.  Unlike the `H`-side bridge (which uses the `s = 0` carrier), this uses the
`s = 3/2` modes, so the `j32` field cannot be about a zero domain. -/
theorem paper1_B32_infinite_of_fourier_equivalences
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ¬ FiniteDimensional ℝ B32 := by
  intro hfinite
  haveI := hfinite
  exact conjugateSymmetricFiniteHs_threeHalves_not_finiteDimensional
    (h.b32.toLinearEquiv.finiteDimensional)

/-- Bridge: in any Fourier-equivalence package, the abstract source space `B32` is nonzero. -/
theorem paper1_B32_nontrivial_of_fourier_equivalences
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Nontrivial B32 := by
  haveI : Nontrivial (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ)) :=
    conjugateSymmetricFiniteHs_threeHalves_nontrivial
  exact h.b32.toLinearEquiv.toEquiv.nontrivial

/-- The exact `B32 →L[ℝ] B12` field produced by explicit Fourier-model equivalences. -/
def paper1J32Field {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) : B32 →L[ℝ] B12 :=
  h.b12.symm.toContinuousLinearMap.comp
    ((conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 / 2 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num)).comp
      h.b32.toContinuousLinearMap)

/-- The exact `B32 →L[ℝ] V` field produced by the same real Fourier-coordinate package. -/
def paper1I32Field {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) : B32 →L[ℝ] V :=
  h.v1.symm.toContinuousLinearMap.comp
    ((conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num)).comp
      h.b32.toContinuousLinearMap)

/-- The transported `H^{3/2} → H¹` inclusion is injective: both Fourier-coordinate
equivalences are injective and the intervening coefficient-preserving inclusion is injective. -/
theorem paper1I32Field_injective {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Function.Injective (paper1I32Field h : B32 → V) := by
  intro f g hfg
  change h.v1.symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 f)) =
    h.v1.symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 g)) at hfg
  have hinclusion := h.v1.symm.injective hfg
  have hfourier :=
    conjugateSymmetricFiniteHsInclusion_injective
      (κ := κ) (s := (1 : ℝ)) (t := (3 / 2 : ℝ)) (by norm_num) hinclusion
  exact h.b32.injective hfourier

/-- The exact `B12 →L[ℝ] H` field produced by the genuine real Fourier scale. -/
def paper1I12Field {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) : B12 →L[ℝ] H :=
  h.h0.symm.toContinuousLinearMap.comp
    ((conjugateSymmetricFiniteHsHalfToZero (κ := κ)).comp
      h.b12.toContinuousLinearMap)

/-- The exact `V →L[ℝ] H` embedding obtained by composing the H¹-to-H⁰ inclusion with the
Fourier identifications already present in the shared package. -/
def paper1EmbField {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) : V →L[ℝ] H :=
  h.h0.symm.toContinuousLinearMap.comp
    ((conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (0 : ℝ))
        (t := (1 : ℝ)) (by norm_num)).comp h.v1.toContinuousLinearMap)

theorem paper1EmbField_injective {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Function.Injective (paper1EmbField h) := by
  intro u v huv
  apply h.v1.injective
  apply conjugateSymmetricFiniteHsInclusion_injective (κ := κ) (s := (0 : ℝ))
    (t := (1 : ℝ)) (by norm_num)
  apply h.h0.symm.injective
  exact huv

theorem paper1I12Field_apply {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B12) :
    paper1I12Field h f = h.h0.symm (conjugateSymmetricFiniteHsHalfToZero (h.b12 f)) := rfl

/-- The exact boundary pairing obtained by transporting the real `L²` inner product through the
Fourier-model maps. -/
def paper1BoundaryPairingField {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    B32 →L[ℝ] B12 →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ (E := H))
    ((paper1I12Field h).comp (paper1J32Field h))
    (paper1I12Field h)

theorem paper1BoundaryPairingField_apply {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B32) (g : B12) :
    paper1BoundaryPairingField h f g =
      inner ℝ (paper1I12Field h (paper1J32Field h f)) (paper1I12Field h g) := by
  rfl

theorem paper1BoundaryPairingField_symm {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f g : B32) :
    paper1BoundaryPairingField h f (paper1J32Field h g) =
      paper1BoundaryPairingField h g (paper1J32Field h f) := by
  rw [paper1BoundaryPairingField_apply, paper1BoundaryPairingField_apply]
  exact real_inner_comm _ _

/-- The two routes from `B32` to `H` commute: both preserve the Fourier coefficient `h.b32 f p`
at every component and frequency.  This is the algebraic square hidden by the paper's convention
that all boundary Sobolev spaces are subspaces of `L²`. -/
theorem paper1_boundary_sobolev_inclusion_square_commutes {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B32) :
    paper1EmbField h (paper1I32Field h f) = paper1I12Field h (paper1J32Field h f) := by
  change h.h0.symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (0 : ℝ)) (t := (1 : ℝ)) (by norm_num)
        (h.v1 (h.v1.symm
          (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 : ℝ))
            (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 f))))) =
    h.h0.symm
      (conjugateSymmetricFiniteHsHalfToZero
        (h.b12 (h.b12.symm
          (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 / 2 : ℝ))
            (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 f)))))
  apply congrArg
  simp only [h.v1.apply_symm_apply, h.b12.apply_symm_apply]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  rw [conjugateSymmetricFiniteHsInclusion_apply_coeff (κ := κ) (s := (0 : ℝ))
      (t := (1 : ℝ)) (by norm_num) _ p,
    conjugateSymmetricFiniteHsInclusion_apply_coeff (κ := κ) (s := (1 : ℝ))
      (t := (3 / 2 : ℝ)) (by norm_num) _ p,
    conjugateSymmetricFiniteHsHalfToZero_apply_coeff (κ := κ) _ p,
    conjugateSymmetricFiniteHsInclusion_apply_coeff (κ := κ) (s := (1 / 2 : ℝ))
      (t := (3 / 2 : ℝ)) (by norm_num) _ p]

/-! This constructor exposes the exact i12 route without accepting a pre-existing i12 map. -/
theorem paper1_i12_field_of_fourier_equivalences {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ∃ i12 : B12 →L[ℝ] H, i12 = paper1I12Field h :=
  ⟨paper1I12Field h, rfl⟩

theorem paper1_emb_field_of_fourier_equivalences {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ∃ emb : V →L[ℝ] H, emb = paper1EmbField h ∧ Function.Injective emb :=
  ⟨paper1EmbField h, rfl, paper1EmbField_injective h⟩

theorem canonicalFourierBoundarySobolevEquivalences_emb_injective (κ : Type*)
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    Function.Injective (paper1EmbField
      (canonicalFourierBoundarySobolevEquivalences κ)) :=
  paper1EmbField_injective (canonicalFourierBoundarySobolevEquivalences κ)

/-- Constructor theorem for the j32 field: the supplied equivalences yield one and only the
displayed continuous linear map. -/
theorem paper1_j32_field_of_fourier_equivalences {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ∃ j32 : B32 →L[ℝ] B12, j32 = paper1J32Field h :=
  ⟨paper1J32Field h, rfl⟩

/-- Constructor theorem for the exact i32 field, using the same real Fourier-coordinate package
as j32 and no pre-existing `Paper1AnalyticInput.i32`. -/
theorem paper1_i32_field_of_fourier_equivalences {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ∃ i32 : B32 →L[ℝ] V, i32 = paper1I32Field h :=
  ⟨paper1I32Field h, rfl⟩

end SteklovLean.BoundaryCircle

namespace SteklovLean.Paper1Input

open SteklovLean.BoundaryCircle

/-- Direct Paper1-facing consumer of the non-circular Fourier reduction of field `H_infinite`. -/
theorem paper1_H_infinite_consumer_of_fourier_equivalences
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    ¬ FiniteDimensional ℝ H :=
  BoundaryCircle.paper1_H_infinite_of_fourier_equivalences h

/-- The boundary part of the Paper 1 input with all four boundary maps and the `L²` pairing
installed from one shared Fourier-equivalence package. -/
structure Paper1BoundaryReductionInput
    (B32 B12 V H κ : Type*)
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ] where
  fourier : FourierBoundarySobolevEquivalences B32 B12 V H κ
  emb : V →L[ℝ] H
  i32 : B32 →L[ℝ] V
  i12 : B12 →L[ℝ] H
  j32 : B32 →L[ℝ] B12
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  bdry_symm : ∀ f g : B32, bdry f (j32 g) = bdry g (j32 f)

/-- Construct the exact boundary fields from the Fourier scale.  Neither the pairing nor its
symmetry is accepted as an input: both are supplied by the real inner product. -/
def paper1_boundary_input_of_fourier_equivalences
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Paper1BoundaryReductionInput B32 B12 V H κ :=
  { fourier := h
    emb := paper1EmbField h
    i32 := paper1I32Field h
    i12 := paper1I12Field h
    j32 := paper1J32Field h
    bdry := paper1BoundaryPairingField h
    bdry_symm := paper1BoundaryPairingField_symm h }

/-- Direct consumer showing that the boundary bridge installs exactly the four Paper 1 maps and
the transported pairing, with symmetry discharged by `paper1BoundaryPairingField_symm`. -/
theorem paper1_boundary_input_of_fourier_equivalences_consumer
    {B32 B12 V H κ : Type*}
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    let I := paper1_boundary_input_of_fourier_equivalences h
    I.emb = paper1EmbField h ∧
      I.i32 = paper1I32Field h ∧
      I.i12 = paper1I12Field h ∧
      I.j32 = paper1J32Field h ∧
      I.bdry = paper1BoundaryPairingField h ∧
      (∀ f g : B32, I.bdry f (I.j32 g) = I.bdry g (I.j32 f)) := by
  dsimp [paper1_boundary_input_of_fourier_equivalences]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact paper1BoundaryPairingField_symm h

/-- The exact boundary bridge is inhabited by the canonical identity-equivalence package. -/
theorem canonicalPaper1BoundaryReductionInput_nonempty (κ : Type*)
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]
    [Nonempty κ] :
    Nonempty (Paper1BoundaryReductionInput
      (ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ))
      (ConjugateSymmetricFiniteHs κ (1 : ℝ))
      (ConjugateSymmetricFiniteHs κ 0) κ) :=
  ⟨paper1_boundary_input_of_fourier_equivalences
    (canonicalFourierBoundarySobolevEquivalences κ)⟩

variable {H V B32 B12 W2 W0 Adata : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
variable [NormedAddCommGroup B12] [NormedSpace ℝ B12]
variable [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
variable [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
variable [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]
variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
variable [Finite κ] [DecidableEq κ] [Nonempty κ]

/-! The following input is deliberately smaller than `Paper1AnalyticInput`: it has no `i32`
field.  Its direct constructor installs all four boundary maps from the common real Fourier
package, so the inclusion square is proved rather than accepted as an interface hypothesis. -/

/-- The portion of the Paper 1 boundary/domain interface that consumes the `H^(3/2) → H^1`
inclusion, with `i32` generated from `fourier` rather than supplied as data. -/
structure Paper1I32ReductionInput
    (H V B32 B12 W2 W0 κ : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ] where
  fourier : FourierBoundarySobolevEquivalences B32 B12 V H κ
  emb : V →L[ℝ] H
  i12 : B12 →L[ℝ] H
  j32 : B32 →L[ℝ] B12
  lap : W2 →L[ℝ] W0
  tr : W2 →L[ℝ] B32
  conormal : W2 →L[ℝ] B12
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  xco : Fin 3 → W2
  S1 : V →L[ℝ] H
  incl_compat : ∀ f : B32,
    emb (paper1I32Field fourier f) = i12 (j32 f)
  S1_compat : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr (xco i)) (conormal u + j32 (tr u)) = 0) →
      S1 (paper1I32Field fourier f) = i12 (conormal u)

/-- Named constructor for the i32 input: all four boundary maps are generated by the shared real
Fourier-coordinate package, and `incl_compat` is discharged by the inclusion-square theorem. -/
def paper1_i32_input_of_fourier_equivalences
    (fourier : FourierBoundarySobolevEquivalences B32 B12 V H κ)
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32) (conormal : W2 →L[ℝ] B12)
    (bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ) (xco : Fin 3 → W2) (S1 : V →L[ℝ] H)
    (hS1 : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr (xco i))
        (conormal u + paper1J32Field fourier (tr u)) = 0) →
      S1 (paper1I32Field fourier f) = paper1I12Field fourier (conormal u)) :
    Paper1I32ReductionInput H V B32 B12 W2 W0 κ :=
  { fourier := fourier
    emb := paper1EmbField fourier
    i12 := paper1I12Field fourier
    j32 := paper1J32Field fourier
    lap := lap
    tr := tr
    conormal := conormal
    bdry := bdry
    xco := xco
    S1 := S1
    incl_compat := paper1_boundary_sobolev_inclusion_square_commutes fourier
    S1_compat := hS1 }

/-- Direct inclusion consumer for the i32 route. -/
theorem paper1_i32_incl_compat_consumer
    (I : Paper1I32ReductionInput H V B32 B12 W2 W0 κ) (f : B32) :
    I.emb (paper1I32Field I.fourier f) = I.i12 (I.j32 f) :=
  I.incl_compat f

/-- Direct consumer for the exact four-map route; compatibility is the square theorem, not an
interface hypothesis. -/
theorem paper1_i32_incl_compat_consumer_of_fourier_equivalences
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B32) :
    paper1EmbField h (paper1I32Field h f) = paper1I12Field h (paper1J32Field h f) :=
  paper1_boundary_sobolev_inclusion_square_commutes h f

/-- Direct domain/compatibility consumer: the `S1` route starts with the constructed
`B32 →L V` map and therefore explicitly traverses `H^(3/2) → H^1`. -/
theorem paper1_i32_S1_compat_consumer
    (I : Paper1I32ReductionInput H V B32 B12 W2 W0 κ)
    (f : B32) (u : W2) (hlap : I.lap u = 0) (htr : I.tr u = f)
    (hboundary : ∀ i, -I.bdry (I.tr (I.xco i))
      (I.conormal u + I.j32 (I.tr u)) = 0) :
    I.S1 (paper1I32Field I.fourier f) = I.i12 (I.conormal u) :=
  I.S1_compat f u hlap htr hboundary

/-- The j32 reduction is connected to the actual Paper 1 interface: after identifying `B32` and
`B12` with the finite Fourier scale, the existing `fb` and `incl_compat` consumers rewrite to
the constructed `paper1J32Field`. -/
theorem paper1_j32_consumers_of_fourier_equivalences
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)
    {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Finite κ] [DecidableEq κ] [Nonempty κ]
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ)
    (hP : P.j32 = paper1J32Field h) :
    (∀ i, P.conormal ((P.xco i : W2)) = -(paper1J32Field h (P.tr ((P.xco i : W2))))) ∧
      (∀ f : B32, P.emb (P.i32 f) = P.i12 (paper1J32Field h f)) := by
  constructor
  · intro i
    rw [← hP]
    exact P.fb i
  · intro f
    rw [← hP]
    exact P.incl_compat f

end SteklovLean.Paper1Input

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.hsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.hsInclusion

/-- info: 'SteklovLean.BoundaryCircle.finiteHsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.finiteHsInclusion

/-- info: 'SteklovLean.BoundaryCircle.not_forall_conjugateSymmetricCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.not_forall_conjugateSymmetricCoeff

/-- info: 'SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_exists

/-- info: 'SteklovLean.BoundaryCircle.paper1J32Field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1J32Field

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_apply

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_apply_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_apply_coeff

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero_apply

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero_apply_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsHalfToZero_apply_coeff

/-- info: 'SteklovLean.BoundaryCircle.paper1I12Field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1I12Field

/-- info: 'SteklovLean.BoundaryCircle.paper1I12Field_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1I12Field_apply

/-- info: 'SteklovLean.BoundaryCircle.paper1BoundaryPairingField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1BoundaryPairingField

/-- info: 'SteklovLean.BoundaryCircle.paper1BoundaryPairingField_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1BoundaryPairingField_apply

/-- info: 'SteklovLean.BoundaryCircle.paper1BoundaryPairingField_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1BoundaryPairingField_symm

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsInclusion_injective

/-- info: 'SteklovLean.BoundaryCircle.paper1EmbField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1EmbField

/-- info: 'SteklovLean.BoundaryCircle.paper1EmbField_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1EmbField_injective

/-- info: 'SteklovLean.BoundaryCircle.paper1_emb_field_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_emb_field_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_emb_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_emb_injective

/-- info: 'SteklovLean.BoundaryCircle.paper1_i12_field_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_i12_field_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.paper1I32Field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1I32Field

/-- info: 'SteklovLean.BoundaryCircle.paper1I32Field_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1I32Field_injective

/-- info: 'SteklovLean.BoundaryCircle.paper1_i32_field_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_i32_field_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.paper1_boundary_sobolev_inclusion_square_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_boundary_sobolev_inclusion_square_commutes

/-- info: 'SteklovLean.Paper1Input.paper1_boundary_input_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_boundary_input_of_fourier_equivalences

/-- info: 'SteklovLean.Paper1Input.paper1_boundary_input_of_fourier_equivalences_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_boundary_input_of_fourier_equivalences_consumer

/-- info: 'SteklovLean.Paper1Input.canonicalPaper1BoundaryReductionInput_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.canonicalPaper1BoundaryReductionInput_nonempty

/-- info: 'SteklovLean.Paper1Input.paper1_i32_input_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_i32_input_of_fourier_equivalences

/-- info: 'SteklovLean.Paper1Input.paper1_i32_incl_compat_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_i32_incl_compat_consumer

/-- info: 'SteklovLean.Paper1Input.paper1_i32_incl_compat_consumer_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_i32_incl_compat_consumer_of_fourier_equivalences

/-- info: 'SteklovLean.Paper1Input.paper1_i32_S1_compat_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_i32_S1_compat_consumer

/-- info: 'SteklovLean.Paper1Input.paper1_j32_consumers_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_j32_consumers_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLp

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLp_apply

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierMode

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLp_apply_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLp_apply_positive

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModes_linearIndependent_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModes_linearIndependent_lp

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModes_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModes_linearIndependent

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_not_finiteDimensional

/-- info: 'SteklovLean.BoundaryCircle.paper1_H_infinite_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_H_infinite_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_H_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.canonicalFourierBoundarySobolevEquivalences_H_infinite

/-- info: 'SteklovLean.Paper1Input.paper1_H_infinite_consumer_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.paper1_H_infinite_consumer_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.finiteHsMeasure_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.finiteHsMeasure_singleton

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeSet_measure_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeSet_measure_ne_top

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLpAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLpAt

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLpAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLpAt_apply

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeLpAt_apply_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeLpAt_apply_positive

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModesAt_linearIndependent_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModesAt_linearIndependent_lp

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModeAt

/-- info: 'SteklovLean.BoundaryCircle.paper1FourierModesAt_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1FourierModesAt_linearIndependent

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsAt_not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsAt_not_finiteDimensional

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsAt_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHsAt_nontrivial

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_threeHalves_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_threeHalves_nontrivial

/-- info: 'SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_threeHalves_not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.conjugateSymmetricFiniteHs_threeHalves_not_finiteDimensional

/-- info: 'SteklovLean.BoundaryCircle.paper1_B32_infinite_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_B32_infinite_of_fourier_equivalences

/-- info: 'SteklovLean.BoundaryCircle.paper1_B32_nontrivial_of_fourier_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.paper1_B32_nontrivial_of_fourier_equivalences

end AxiomCheck
