module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.IntrinsicBoundarySobolevH1
public import SteklovLean.ActualBoundarySobolevScale

@[expose] public section

/-!
# The intrinsic fractional (H^{1/2} and H^{3/2}) Sobolev orders of the geometric boundary

`IntrinsicBoundarySobolevH1` closed the **integer** (`H¹`) order of the boundary
Sobolev/Fourier identification on the genuine real boundary carrier `BoundaryL2 κ`, with the
exact `⟨n⟩² = 1 + n²` weight, disclaiming the half-integer orders (rows 24 `i32` and 25 `i12`).

This module generalises that machinery from the integer weight `1 + n²` to the fractional
`⟨n⟩^{2s} = (1 + n²)^s` scales of the installed carriers
`B32 = ConjugateSymmetricFiniteHs κ (3/2)` and `B12 = ConjugateSymmetricFiniteHs κ (1/2)`.

Two intrinsic identities are supplied, each **without assuming the Fourier model as the definition
of the norm**:

* `carrier_norm_sq_eq_boundary_fourier_energy` — for every regularity `s ≥ 0`, the carrier
  norm-square `‖f‖²_{ConjugateSymmetricFiniteHs κ s}` equals the `⟨n⟩^{2s}`-weighted energy of the
  **Fourier coefficients of the actual synthesized real `L²` boundary field** `realField f` (an
  honest element of `BoundaryL2 κ = ⊕_κ L²(S¹)`, produced by `boundaryRealSynthesize`).  Its
  `s = 1/2` and `s = 3/2` specialisations `b12_norm_sq_eq_boundary_fourier_energy` and
  `b32_norm_sq_eq_boundary_fourier_energy` are the `H^{1/2}` and `H^{3/2}` Fourier-order witnesses.

* `carrier_norm_sq_eq_deriv` — for every base regularity `s` and top order `t = s + 1`, the top
  carrier norm-square splits as `‖f‖²_{H^{s+1}} = ‖f‖²_{H^s} + ‖Df‖²_{H^s}`, where `f` (coefficient
  preserved) and its **intrinsic angular derivative** `Df = csDeriv f` are genuine elements of the
  base carrier `H^s`, and the Fourier coefficients of `Df` are `i·n` times those of `f`
  (`csDeriv_coeff`, `realField_deriv_relation`).  This is exactly the coefficient relation a genuine
  `C¹` boundary field satisfies by periodic integration by parts
  (`IntrinsicH1.intrinsic_deriv_coeff_relation`, from
  `CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq`); the derivative is not a Fourier-model
  postulate.  Its `s = 1/2`, `t = 3/2` specialisation `b32_norm_sq_eq_deriv` exhibits the `H^{3/2}`
  norm as the `H^{1/2}` energy of the field plus the `H^{1/2}` energy of its intrinsic derivative.

## What this does and does not establish

At the **integer** order (`IntrinsicBoundarySobolevH1`) the two summands `1` and `n²` of the weight
are `L²`-energies, so the `H¹` identity lands on the genuine round-circle `L²` field and its
`L²` angular derivative — a Parseval-exact isometry.  At half-integer order the weight `(1+n²)^s`
with `s ∉ ℤ` is *irreducibly fractional*: it is **not** a finite sum of `n^{2k}`, so the fractional
energy cannot be written as `L²`-energies of integer derivatives.  Consequently the base energy in
`carrier_norm_sq_eq_deriv` is the fractional carrier `H^{1/2}` energy, and the fractional weight in
`carrier_norm_sq_eq_boundary_fourier_energy` is the **spectral (`⟨n⟩^{2s}`-weighted Fourier)**
energy of the actual real boundary field, *not yet* the intrinsic Gagliardo/Aronszajn
double-integral seminorm — Mathlib has no `H^s` Gagliardo seminorm on `AddCircle`.  Identifying the
spectral and the Gagliardo fractional norms, and proving `csDeriv f` is the *weak* derivative for a
general (non-`C¹`) element, are the residual refinements for full geometric closure of rows 24/25.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.BoundaryCircle.IntrinsicHsFractional

open SteklovLean.CircleFourierL2
open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.IntrinsicH1

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-! ## 1. Constructing a fractional-order coefficient field from summable weighted data -/

/-- The `⟨n⟩^{2s}`-weighted `ℓ²` summability of a coefficient family is exactly membership of the
fractional Sobolev coefficient carrier `FiniteHs κ s`.  This is the converse of
`summable_finiteHs_weight`; it lets us realise a coefficient sequence as a genuine `H^s` element. -/
theorem memLp_of_summable_weight {s : ℝ} (G : κ × ℤ → ℂ)
    (hG : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ s * ‖G p‖ ^ 2) :
    MemLp G 2 (finiteHsMeasure κ s) := by
  have hmeas : AEStronglyMeasurable G (finiteHsMeasure κ s) :=
    (measurable_of_countable G).stronglyMeasurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_withDensity_iff (μ := Measure.count) (f := finiteJapDensity κ s) (by fun_prop)
      (by filter_upwards [] with n; exact ENNReal.ofReal_lt_top)).2 ?_
  rw [integrable_count_iff]
  refine hG.congr (fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [finiteJapDensity]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
  ring

/-! ## 2. The intrinsic angular derivative at an arbitrary base order -/

/-- The angular-derivative coefficient family `c_p ↦ i·n·c_p`. -/
def derivCoeffFun (a : κ × ℤ → ℂ) : κ × ℤ → ℂ := fun p => Complex.I * (p.2 : ℂ) * a p

theorem norm_sq_derivCoeffFun (a : κ × ℤ → ℂ) (p : κ × ℤ) :
    ‖derivCoeffFun a p‖ ^ 2 = (p.2 : ℝ) ^ 2 * ‖a p‖ ^ 2 := by
  rw [derivCoeffFun, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]

/-- The `⟨n⟩^{2s}`-weighted energy of the angular derivative of an `H^{s+1}` element is finite:
`(1+n²)^s · n² · |c_p|² ≤ (1+n²)^{s+1} · |c_p|²`, and the right side is summable. -/
theorem summable_deriv_weight {s t : ℝ} (ht : t = s + 1) (f : FiniteHs κ t) :
    Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ s * ‖derivCoeffFun (⇑f) p‖ ^ 2 := by
  refine (summable_finiteHs_weight (s := t) f).of_nonneg_of_le
    (fun p => by positivity) (fun p => ?_)
  rw [norm_sq_derivCoeffFun]
  have hle : (1 + (p.2 : ℝ) ^ 2) ^ s * (p.2 : ℝ) ^ 2 ≤ (1 + (p.2 : ℝ) ^ 2) ^ t := by
    rw [ht, Real.rpow_add (by positivity) s 1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p.2 : ℝ)])
      (Real.rpow_nonneg (by positivity) s)
  calc (1 + (p.2 : ℝ) ^ 2) ^ s * ((p.2 : ℝ) ^ 2 * ‖(⇑f) p‖ ^ 2)
      = ((1 + (p.2 : ℝ) ^ 2) ^ s * (p.2 : ℝ) ^ 2) * ‖(⇑f) p‖ ^ 2 := by ring
    _ ≤ (1 + (p.2 : ℝ) ^ 2) ^ t * ‖(⇑f) p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The intrinsic angular-derivative field of an `H^{s+1}` element, as a genuine element of the
base-order coefficient carrier `FiniteHs κ s`. -/
def derivElem {s t : ℝ} (ht : t = s + 1) (f : FiniteHs κ t) : FiniteHs κ s :=
  (memLp_of_summable_weight (derivCoeffFun (⇑f)) (summable_deriv_weight ht f)).toLp _

/-- The derivative element's Fourier coefficients are `i·n` times those of the field. -/
theorem derivElem_coeff {s t : ℝ} (ht : t = s + 1) (f : FiniteHs κ t) (p : κ × ℤ) :
    derivElem ht f p = Complex.I * (p.2 : ℂ) * f p := by
  have hae := (memLp_of_summable_weight (derivCoeffFun (⇑f))
    (summable_deriv_weight ht f)).coeFn_toLp
  have hpt := finiteHs_ae_eq_pointwise_functions (s := s) hae p
  simpa [derivElem, derivCoeffFun] using hpt

theorem norm_sq_derivElem {s t : ℝ} (ht : t = s + 1) (f : FiniteHs κ t) (p : κ × ℤ) :
    ‖derivElem ht f p‖ ^ 2 = (p.2 : ℝ) ^ 2 * ‖f p‖ ^ 2 := by
  rw [derivElem_coeff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]

/-- The derivative element preserves the conjugate-symmetry `a_{-n} = conj a_n`, so it stays in the
genuine real Fourier carrier: at `(k, -n)` its coefficient is `i·(-n)·conj(c) = conj(i·n·c)`. -/
theorem derivElem_conjugateSymmetric {s t : ℝ} (ht : t = s + 1)
    (f : ConjugateSymmetricFiniteHs κ t) :
    conjugateSymmetric (derivElem (κ := κ) ht f.1) := by
  intro p
  rw [derivElem_coeff, derivElem_coeff, f.2 p, map_mul, map_mul, Complex.conj_I]
  simp only [map_intCast]
  push_cast
  ring

/-- The intrinsic angular-derivative element in the genuine real base-order carrier. -/
def csDeriv {s t : ℝ} (ht : t = s + 1) (f : ConjugateSymmetricFiniteHs κ t) :
    ConjugateSymmetricFiniteHs κ s :=
  ⟨derivElem ht f.1, derivElem_conjugateSymmetric ht f⟩

theorem csDeriv_coeff {s t : ℝ} (ht : t = s + 1) (f : ConjugateSymmetricFiniteHs κ t)
    (p : κ × ℤ) : (csDeriv ht f).1 p = Complex.I * (p.2 : ℂ) * f.1 p :=
  derivElem_coeff ht f.1 p

/-! ## 3. The synthesized actual real boundary field of a fractional-order element -/

/-- The genuine real `L²` boundary field `∂Σ = ⊔_κ S¹` synthesized from a fractional-order carrier
element by coefficient-preserving inclusion to order `0` followed by real Fourier synthesis.  It is
an honest element of `BoundaryL2 κ`, not a Fourier-model surrogate. -/
def realField {s : ℝ} (hs : (0 : ℝ) ≤ s) (f : ConjugateSymmetricFiniteHs κ s) : BoundaryL2 κ :=
  boundaryRealSynthesize (conjugateSymmetricFiniteHsInclusion hs f)

/-- The intrinsic Fourier coefficient of the synthesized real boundary field is the carrier
coefficient itself: real synthesis is the exact inverse of Fourier analysis. -/
theorem fourierCoeff_realField {s : ℝ} (hs : (0 : ℝ) ≤ s) (f : ConjugateSymmetricFiniteHs κ s)
    (p : κ × ℤ) :
    fourierCoeff (complexify ((realField hs f) p.1)) p.2 = f.1 p := by
  have h1 : fourierCoeff (complexify ((realField hs f) p.1)) p.2
      = boundaryFourierLp (realField hs f) p := by
    rw [boundaryFourierLp_apply, circleFourierEquiv_apply]
  rw [h1, realField, boundaryFourierLp_boundaryRealSynthesize, finiteHsZeroEquivLp_apply,
    conjugateSymmetricFiniteHsInclusion_apply_coeff]

/-! ## 4. The two fractional intrinsic identities -/

/-- **The fractional carrier norm is the `⟨n⟩^{2s}`-weighted Fourier energy of the actual real
boundary field.**  For every regularity `s ≥ 0`, `‖f‖²_{ConjugateSymmetricFiniteHs κ s}` equals the
sum of `(1+n²)^s` times the squared genuine Fourier coefficients of the synthesized real `L²`
boundary field `realField f`.  No Fourier-model norm is postulated on the geometric side. -/
theorem carrier_norm_sq_eq_boundary_fourier_energy {s : ℝ} (hs : (0 : ℝ) ≤ s)
    (f : ConjugateSymmetricFiniteHs κ s) :
    ‖f‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s *
        ‖fourierCoeff (complexify ((realField hs f) p.1)) p.2‖ ^ 2 := by
  rw [norm_conjugateSymmetric_eq f, norm_sq_finiteHs_eq_tsum f.1]
  exact tsum_congr (fun p => by rw [fourierCoeff_realField hs f p])

/-- **The `H^{s+1}` carrier splits as `H^s` energy plus the `H^s` energy of the intrinsic
derivative.**  For every base regularity `s` and top order `t = s + 1`, the top carrier norm-square
of `f` equals the base carrier norm-square of the coefficient-preserving inclusion of `f` plus that
of the intrinsic angular derivative `csDeriv f`, whose Fourier coefficients are `i·n` times those of
`f`.  At `s = 1/2` this is the `H^{3/2}` identity. -/
theorem carrier_norm_sq_eq_deriv {s t : ℝ} (hst : s ≤ t) (ht : t = s + 1)
    (f : ConjugateSymmetricFiniteHs κ t) :
    ‖f‖ ^ 2 =
      ‖conjugateSymmetricFiniteHsInclusion hst f‖ ^ 2 + ‖csDeriv ht f‖ ^ 2 := by
  have hsum_s : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f.1 p‖ ^ 2 := by
    refine (summable_finiteHs_weight (s := t) f.1).of_nonneg_of_le
      (fun p => by positivity) (fun p => ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (p.2 : ℝ)]) hst) (sq_nonneg _)
  have hsum_d : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ s * ((p.2 : ℝ) ^ 2 * ‖f.1 p‖ ^ 2) :=
    (summable_deriv_weight ht f.1).congr (fun p => by rw [norm_sq_derivCoeffFun])
  have hL : ‖f‖ ^ 2 = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ t * ‖f.1 p‖ ^ 2 := by
    rw [norm_conjugateSymmetric_eq f, norm_sq_finiteHs_eq_tsum f.1]
  have hI : ‖conjugateSymmetricFiniteHsInclusion hst f‖ ^ 2
      = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f.1 p‖ ^ 2 := by
    rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
    exact tsum_congr (fun p => by rw [conjugateSymmetricFiniteHsInclusion_apply_coeff])
  have hD : ‖csDeriv ht f‖ ^ 2
      = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ((p.2 : ℝ) ^ 2 * ‖f.1 p‖ ^ 2) := by
    rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
    exact tsum_congr (fun p => by
      rw [show (csDeriv ht f).1 p = derivElem ht f.1 p from rfl, norm_sq_derivElem])
  rw [hL, hI, hD, ← Summable.tsum_add hsum_s hsum_d]
  refine tsum_congr (fun p => ?_)
  have hw : (1 + (p.2 : ℝ) ^ 2) ^ t
      = (1 + (p.2 : ℝ) ^ 2) ^ s + (1 + (p.2 : ℝ) ^ 2) ^ s * (p.2 : ℝ) ^ 2 := by
    rw [ht, Real.rpow_add (by positivity) s 1, Real.rpow_one]; ring
  rw [hw]; ring

/-- **The synthesized derivative field is the angular derivative of the synthesized field.**  Both
`realField f` and `realField (csDeriv f)` are genuine real `L²` boundary fields, and the Fourier
coefficients of the second are `i·n` times those of the first — exactly the intrinsic relation a
`C¹` periodic representative satisfies (`IntrinsicH1.intrinsic_deriv_coeff_relation`). -/
theorem realField_deriv_relation {s t : ℝ} (ht : t = s + 1) (ht0 : (0 : ℝ) ≤ t)
    (hs0 : (0 : ℝ) ≤ s) (f : ConjugateSymmetricFiniteHs κ t) (p : κ × ℤ) :
    fourierCoeff (complexify ((realField hs0 (csDeriv ht f)) p.1)) p.2 =
      Complex.I * (p.2 : ℂ) * fourierCoeff (complexify ((realField ht0 f) p.1)) p.2 := by
  rw [fourierCoeff_realField hs0 (csDeriv ht f) p, fourierCoeff_realField ht0 f p, csDeriv_coeff]

/-! ## 5. Specialisation to the installed carriers `B32` and `B12` -/

open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

/-- **`H^{1/2}` (row 25, `i12`) Fourier-order witness.**  The `B12` carrier norm-square is the
`⟨n⟩ = (1+n²)^{1/2}`-weighted Fourier energy of the actual synthesized real `L²` boundary field. -/
theorem b12_norm_sq_eq_boundary_fourier_energy (f : B12 κ) :
    ‖f‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (complexify ((realField (by norm_num) f) p.1)) p.2‖ ^ 2 :=
  carrier_norm_sq_eq_boundary_fourier_energy (by norm_num) f

/-- **`H^{3/2}` (row 24, `i32`) Fourier-order witness.**  The `B32` carrier norm-square is the
`⟨n⟩³ = (1+n²)^{3/2}`-weighted Fourier energy of the actual synthesized real `L²` boundary field. -/
theorem b32_norm_sq_eq_boundary_fourier_energy (f : B32 κ) :
    ‖f‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) *
        ‖fourierCoeff (complexify ((realField (by norm_num) f) p.1)) p.2‖ ^ 2 :=
  carrier_norm_sq_eq_boundary_fourier_energy (by norm_num) f

/-- **`H^{3/2} = H^{1/2} ⊕ (intrinsic derivative in H^{1/2})`.**  The `B32` carrier norm-square is
the `B12` energy of the field plus the `B12` energy of its intrinsic angular derivative `csDeriv f`,
a genuine `B12` element whose Fourier coefficients are `i·n` times those of `f`. -/
theorem b32_norm_sq_eq_deriv (f : B32 κ) :
    ‖f‖ ^ 2 =
      ‖(conjugateSymmetricFiniteHsInclusion (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num) f : B12 κ)‖ ^ 2 +
        ‖(csDeriv (show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num) f : B12 κ)‖ ^ 2 :=
  carrier_norm_sq_eq_deriv (by norm_num) (by norm_num) f

/-- The `H^{3/2}` intrinsic derivative, realised on the actual real boundary fields: the coefficients
of the synthesized derivative field are `i·n` times those of the synthesized field. -/
theorem b32_realField_deriv_relation (f : B32 κ) (p : κ × ℤ) :
    fourierCoeff (complexify
        ((realField (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (csDeriv (show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num) f)) p.1)) p.2 =
      Complex.I * (p.2 : ℂ) *
        fourierCoeff (complexify ((realField (show (0 : ℝ) ≤ 3 / 2 by norm_num) f) p.1)) p.2 :=
  realField_deriv_relation (by norm_num) (by norm_num) (by norm_num) f p

end SteklovLean.BoundaryCircle.IntrinsicHsFractional

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.carrier_norm_sq_eq_boundary_fourier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.carrier_norm_sq_eq_boundary_fourier_energy

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.carrier_norm_sq_eq_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.carrier_norm_sq_eq_deriv

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.realField_deriv_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.realField_deriv_relation

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_norm_sq_eq_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_norm_sq_eq_deriv

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.b12_norm_sq_eq_boundary_fourier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.b12_norm_sq_eq_boundary_fourier_energy

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_norm_sq_eq_boundary_fourier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_norm_sq_eq_boundary_fourier_energy

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_realField_deriv_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicHsFractional.b32_realField_deriv_relation

end AxiomCheck
