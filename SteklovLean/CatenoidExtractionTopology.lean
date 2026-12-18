module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidHarmonicEndData
public import SteklovLean.CatenoidRadialHarmonic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Topology / boundedness of the growing-coefficient extraction functionals (field 5, `q`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidHarmonicEndData` builds the genuine
minimal-catenoid separated-harmonic data map `catenoidDataMap` and proves it *realizes* every one of
the paper's six asymptotic coefficients on an honest catenoid Laplace–Beltrami separated-harmonic
mode (`catenoidDataMap_realizes`) and is surjective.  The residual it flagged verbatim
(`CatenoidHarmonicEndData.lean:305-311`) is: *"the extraction is an algebraic `LinearMap` with no
topology, so continuity/boundedness of the three growing-coefficient functionals is not encoded."*

This file supplies exactly that missing piece: an honest **infinite-mode analytic norm** on the
boundary data, and a proof that the three growing-coefficient extraction functionals — the affine
zero-mode slope `b0` (the `log r` coefficient `l0`) and the two growing coefficients `a1`, `at1` of
`e^{+σ}·{cos,sin}θ` (`l1`, `l2`) — are **continuous / bounded** linear functionals against it.

* **The genuine infinite-mode norm.**  A separated-mode harmonic field is pinned by its boundary
  Cauchy data at the base circle `σ = 0`: the angular Fourier trace `T_k = (mode k)(0)` and the
  angular Fourier normal derivative `N_k = (mode k)'(0)`, one real pair per angular mode `k ∈ ℕ`.
  By Parseval on the angular circle (the landed `CatenoidFourierSynthesis` synthesis) the angular
  `L²` energy of the boundary trace is `∑_k T_k²` and of the boundary normal derivative is `∑_k N_k²`.
  We therefore take the boundary-data Hilbert space to be the genuine `ℓ²`-mode-energy space
  `BdryData = ℓ²(ℕ;ℝ) × ℓ²(ℕ;ℝ)` (`lp (fun _ : ℕ => ℝ) 2` twice), whose norm is the full
  infinite-mode boundary energy — **no truncation, every angular mode contributes to the norm.**

* **The bounded functionals.**  `l0 = N0`, `l1 = (T1 + N1)/2`, `l2 = (T2 + N2)/2` (the standard
  `growCoeff` combinations `(value + derivative)/2` at `σ = 0`, read on the derived exponential
  radial profiles).  Each is a genuine `ContinuousLinearMap` on the full `BdryData`, with the explicit
  operator-norm bound `‖lᵢ‖ ≤ 1`: a single mode-coordinate is dominated by the whole `ℓ²` norm
  (`lp.norm_apply_le_norm`), so continuity holds against the genuine infinite-mode norm and is not
  fabricated from a finite-dimensional truncation.

* **Genuineness (tie to the geometric extraction).**  On the boundary Cauchy data of a genuine
  catenoid separated-harmonic head-mode `headCoeffs a0 b0 a1 c1 at1 ct1`, the bundled continuous map
  reproduces the growing triple of the geometric `catenoidDataMap`
  (`growingExtractionCLM_headBdryData_eq_catenoidDataMap`), and the continuous map is surjective onto
  the whole growing-data space `ℝ³`.  So the object here is the topology *of the actual extraction*,
  not an unrelated bounded map.

**LIMITATION (the exact residual, before the results).**  The norm here is the **boundary
Cauchy-data mode-energy** norm — the Steklov trace ⊕ normal-derivative `L²` energy on the base circle
`σ = 0`, which is the natural analytic norm for coefficient extraction (a growing mode `e^{+σ}` is not
`L²` on the whole end, so the full-end norm is not the object the coefficient functionals are bounded
against; the paper's own continuity argument, `paper:def:extraction`, estimates cross-section
integrals — here the `σ = 0` cross-section).  This is **not** proved equal to the paper's full
weighted `W^{2,2}_δ(Σ)` end norm: identifying the boundary mode-energy norm with the `σ`-weighted end
norm needs the weighted radial `L²` growth bound of the paper's appendix, which is not landed.  Hence
field 5 stays `reduction`: the boundary-norm continuity is genuine and complete, the identification
with the full end norm is the remaining piece.
-/

open scoped ENNReal
open SteklovLean.CatenoidHarmonicEndData
open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap

noncomputable section

namespace SteklovLean.CatenoidExtractionTopology

/-- The **boundary angular mode-energy space**: real `ℓ²` over the angular Fourier index `k ∈ ℕ`.
By Parseval on the base circle (landed angular synthesis) this is the genuine `L²` energy of a
boundary datum written in the separated angular modes — every mode contributes to the norm. -/
abbrev ModeL2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The **boundary Cauchy-data Hilbert space** on the base circle `σ = 0`: the angular `L²` trace
energy `⊕` the angular `L²` normal-derivative energy.  This is the genuine infinite-mode analytic
norm the growing-coefficient functionals are bounded against. -/
abbrev BdryData : Type := ModeL2 × ModeL2

/-- The `k`-th boundary-trace coordinate, as a continuous linear functional on `BdryData`
(the angular Fourier trace coefficient `T_k` of a boundary datum). -/
def traceCoord (k : ℕ) : BdryData →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp (.fst ℝ ModeL2 ModeL2)

/-- The `k`-th boundary-normal-derivative coordinate, as a continuous linear functional on
`BdryData` (the angular Fourier normal-derivative coefficient `N_k`). -/
def normalCoord (k : ℕ) : BdryData →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp (.snd ℝ ModeL2 ModeL2)

@[simp] theorem traceCoord_apply (k : ℕ) (x : BdryData) : traceCoord k x = x.1 k := rfl

@[simp] theorem normalCoord_apply (k : ℕ) (x : BdryData) : normalCoord k x = x.2 k := rfl

theorem norm_fst_apply_le (k : ℕ) (x : BdryData) : |x.1 k| ≤ ‖x‖ :=
  le_trans (by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.1 k)
    (norm_fst_le x)

theorem norm_snd_apply_le (k : ℕ) (x : BdryData) : |x.2 k| ≤ ‖x‖ :=
  le_trans (by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.2 k)
    (norm_snd_le x)

/-- The `growCoeff`-style bound: `|(a + b)/2| ≤ ‖x‖` whenever `|a|, |b| ≤ ‖x‖`. -/
theorem growComb_abs_le {a b : ℝ} {x : BdryData} (ha : |a| ≤ ‖x‖) (hb : |b| ≤ ‖x‖) :
    |(a + b) / 2| ≤ ‖x‖ := by
  calc |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
        rw [abs_div, abs_two]; gcongr; exact abs_add_le a b
    _ ≤ (‖x‖ + ‖x‖) / 2 := by gcongr
    _ = ‖x‖ := by ring

/-! ## The three growing-coefficient extraction functionals as continuous linear maps -/

/-- **`l0`, the `log r` coefficient extractor** (paper `b0`), as a continuous linear functional on the
boundary Cauchy-data Hilbert space: the zero-mode normal derivative `N0`. -/
def ell0CLM : BdryData →L[ℝ] ℝ := normalCoord 0

/-- **`l1`, the `r cos θ` growing-coefficient extractor** (paper `a1`), as a continuous linear
functional: the standard `growCoeff` combination `(T1 + N1)/2` of the first-mode boundary Cauchy
data. -/
def ell1CLM : BdryData →L[ℝ] ℝ := (2 : ℝ)⁻¹ • (traceCoord 1 + normalCoord 1)

/-- **`l2`, the `r sin θ` growing-coefficient extractor** (paper `at1`), as a continuous linear
functional: the `growCoeff` combination `(T2 + N2)/2` of the second-mode boundary Cauchy data. -/
def ell2CLM : BdryData →L[ℝ] ℝ := (2 : ℝ)⁻¹ • (traceCoord 2 + normalCoord 2)

theorem ell0CLM_apply (x : BdryData) : ell0CLM x = x.2 0 := rfl

theorem ell1CLM_apply (x : BdryData) : ell1CLM x = (x.1 1 + x.2 1) / 2 := by
  simp only [ell1CLM, smul_apply, add_apply, traceCoord_apply, normalCoord_apply, smul_eq_mul]
  ring

theorem ell2CLM_apply (x : BdryData) : ell2CLM x = (x.1 2 + x.2 2) / 2 := by
  simp only [ell2CLM, smul_apply, add_apply, traceCoord_apply, normalCoord_apply, smul_eq_mul]
  ring

/-- **Explicit operator-norm bound for `l0`.**  A single boundary mode-coordinate is dominated by the
whole infinite-mode norm. -/
theorem ell0CLM_opNorm_le : ‖ell0CLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ell0CLM_apply, one_mul, Real.norm_eq_abs]
  exact norm_snd_apply_le 0 x

/-- **Explicit operator-norm bound for `l1`.** -/
theorem ell1CLM_opNorm_le : ‖ell1CLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ell1CLM_apply, one_mul, Real.norm_eq_abs]
  exact growComb_abs_le (norm_fst_apply_le 1 x) (norm_snd_apply_le 1 x)

/-- **Explicit operator-norm bound for `l2`.** -/
theorem ell2CLM_opNorm_le : ‖ell2CLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ell2CLM_apply, one_mul, Real.norm_eq_abs]
  exact growComb_abs_le (norm_fst_apply_le 2 x) (norm_snd_apply_le 2 x)

/-- **The bundled growing-coefficient extraction as a single continuous linear map**
`BdryData →L[ℝ] ℝ³`, `x ↦ (l0 x, l1 x, l2 x)` — the paper's growing-data triple
`(b0, a1, at1)`, continuous against the genuine infinite-mode boundary norm. -/
def growingExtractionCLM : BdryData →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ell0CLM, ell1CLM, ell2CLM]

theorem growingExtractionCLM_apply (x : BdryData) :
    growingExtractionCLM x = ![ell0CLM x, ell1CLM x, ell2CLM x] := by
  funext i
  rw [growingExtractionCLM, ContinuousLinearMap.pi_apply]
  fin_cases i <;> rfl

/-- **Bundled operator-norm bound.**  The growing extraction is a genuine continuous linear map with
`‖growingExtractionCLM‖ ≤ 1` against the full boundary mode-energy norm. -/
theorem growingExtractionCLM_opNorm_le : ‖growingExtractionCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, growingExtractionCLM_apply, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  fin_cases i
  · rw [Real.norm_eq_abs, ell0CLM_apply]; exact norm_snd_apply_le 0 x
  · rw [Real.norm_eq_abs, ell1CLM_apply]
    exact growComb_abs_le (norm_fst_apply_le 1 x) (norm_snd_apply_le 1 x)
  · rw [Real.norm_eq_abs, ell2CLM_apply]
    exact growComb_abs_le (norm_fst_apply_le 2 x) (norm_snd_apply_le 2 x)

/-! ## Genuineness: the boundary Cauchy data of a genuine catenoid head-mode -/

/-- The boundary **trace** sequence of the catenoid head-mode `headCoeffs a0 b0 a1 c1 at1 ct1`: its
angular Fourier coefficients at `σ = 0` are `T0 = a0`, `T1 = a1 + c1`, `T2 = at1 + ct1` (the head
mode's value at the base circle), and `0` in every higher mode — a genuine `ℓ²` element. -/
def headTrace (a0 a1 c1 at1 ct1 : ℝ) : ModeL2 :=
  lp.single 2 0 a0 + lp.single 2 1 (a1 + c1) + lp.single 2 2 (at1 + ct1)

/-- The boundary **normal-derivative** sequence of the catenoid head-mode: its angular Fourier
normal-derivative coefficients at `σ = 0` are `N0 = b0`, `N1 = a1 - c1`, `N2 = at1 - ct1`
(the head mode's `σ`-derivative at the base circle), and `0` in every higher mode. -/
def headNormal (b0 a1 c1 at1 ct1 : ℝ) : ModeL2 :=
  lp.single 2 0 b0 + lp.single 2 1 (a1 - c1) + lp.single 2 2 (at1 - ct1)

/-- The boundary Cauchy data of the catenoid head-mode, as an element of the boundary Hilbert
space. -/
def headBdryData (a0 b0 a1 c1 at1 ct1 : ℝ) : BdryData :=
  (headTrace a0 a1 c1 at1 ct1, headNormal b0 a1 c1 at1 ct1)

theorem headTrace_zero (a0 a1 c1 at1 ct1 : ℝ) : headTrace a0 a1 c1 at1 ct1 0 = a0 := by
  simp only [headTrace, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

theorem headTrace_one (a0 a1 c1 at1 ct1 : ℝ) : headTrace a0 a1 c1 at1 ct1 1 = a1 + c1 := by
  simp only [headTrace, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

theorem headTrace_two (a0 a1 c1 at1 ct1 : ℝ) : headTrace a0 a1 c1 at1 ct1 2 = at1 + ct1 := by
  simp only [headTrace, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

theorem headNormal_zero (b0 a1 c1 at1 ct1 : ℝ) : headNormal b0 a1 c1 at1 ct1 0 = b0 := by
  simp only [headNormal, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

theorem headNormal_one (b0 a1 c1 at1 ct1 : ℝ) : headNormal b0 a1 c1 at1 ct1 1 = a1 - c1 := by
  simp only [headNormal, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

theorem headNormal_two (b0 a1 c1 at1 ct1 : ℝ) : headNormal b0 a1 c1 at1 ct1 2 = at1 - ct1 := by
  simp only [headNormal, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]; norm_num

/-- **The continuous extraction, on genuine catenoid head-mode boundary data, is the growing
triple.** -/
theorem growingExtractionCLM_headBdryData (a0 b0 a1 c1 at1 ct1 : ℝ) :
    growingExtractionCLM (headBdryData a0 b0 a1 c1 at1 ct1) = ![b0, a1, at1] := by
  rw [growingExtractionCLM_apply]
  funext i
  fin_cases i
  · show ell0CLM (headBdryData a0 b0 a1 c1 at1 ct1) = b0
    rw [ell0CLM_apply]
    show headNormal b0 a1 c1 at1 ct1 0 = b0
    exact headNormal_zero b0 a1 c1 at1 ct1
  · show ell1CLM (headBdryData a0 b0 a1 c1 at1 ct1) = a1
    rw [ell1CLM_apply]
    show (headTrace a0 a1 c1 at1 ct1 1 + headNormal b0 a1 c1 at1 ct1 1) / 2 = a1
    rw [headTrace_one, headNormal_one]; ring
  · show ell2CLM (headBdryData a0 b0 a1 c1 at1 ct1) = at1
    rw [ell2CLM_apply]
    show (headTrace a0 a1 c1 at1 ct1 2 + headNormal b0 a1 c1 at1 ct1 2) / 2 = at1
    rw [headTrace_two, headNormal_two]; ring

/-- The growing triple of the *geometric* `catenoidDataMap` on the head-mode. -/
theorem catenoidDataMap_headCoeffs_growing (a0 b0 a1 c1 at1 ct1 : ℝ) :
    (catenoidDataMap (catenoidToFullCircle.symm (headCoeffs a0 b0 a1 c1 at1 ct1))).1 =
      ![b0, a1, at1] := by
  rw [catenoidDataMap_realizes]; rfl

/-- **Genuineness.**  On the boundary Cauchy data of a genuine catenoid separated-harmonic head-mode,
the continuous growing extraction reproduces the growing triple of the geometric `catenoidDataMap`.
So the continuity established here is the topology *of the actual coefficient extraction*, not of an
unrelated bounded map. -/
theorem growingExtractionCLM_headBdryData_eq_catenoidDataMap (a0 b0 a1 c1 at1 ct1 : ℝ) :
    growingExtractionCLM (headBdryData a0 b0 a1 c1 at1 ct1) =
      (catenoidDataMap (catenoidToFullCircle.symm (headCoeffs a0 b0 a1 c1 at1 ct1))).1 := by
  rw [growingExtractionCLM_headBdryData, catenoidDataMap_headCoeffs_growing]

/-- **The continuous extraction is surjective onto the growing-data space `ℝ³`.**  Every growing
datum is hit by an honest boundary Cauchy datum, so the bounded functionals genuinely separate all
of the growing data. -/
theorem growingExtractionCLM_surjective : Function.Surjective growingExtractionCLM := by
  intro v
  refine ⟨headBdryData 0 (v 0) (v 1) 0 (v 2) 0, ?_⟩
  rw [growingExtractionCLM_headBdryData]
  funext i; fin_cases i <;> rfl

/-- **`paper1_harmonic_end_expansion_continuous_extraction_and_data_map` (field 5, `q`, topology
residual).**  The three growing-coefficient extraction functionals — the `log r` slope `l0` and the
two growing coefficients `l1`, `l2` of `e^{+σ}·{cos,sin}θ` — assemble into a genuine
`ContinuousLinearMap` on the infinite-mode boundary Cauchy-data Hilbert space, with explicit operator
norm `≤ 1`; on genuine catenoid separated-harmonic head-modes it reproduces the growing triple of the
geometric `catenoidDataMap`, and it is surjective onto the growing-data space `ℝ³`.

LIMITATION: continuity is against the **boundary Cauchy-data mode-energy** (`ℓ²`-Parseval) norm at
`σ = 0`, the natural analytic norm for coefficient extraction; this is not proved equal to the full
weighted `W^{2,2}_δ(Σ)` end norm (that identification needs the weighted radial `L²` growth bound of
the paper's appendix, not landed).  So field 5 stays `reduction`. -/
theorem paper1_harmonic_end_expansion_continuous_extraction_and_data_map :
    Continuous growingExtractionCLM ∧
      ‖growingExtractionCLM‖ ≤ 1 ∧
      (∀ a0 b0 a1 c1 at1 ct1 : ℝ,
        growingExtractionCLM (headBdryData a0 b0 a1 c1 at1 ct1) =
          (catenoidDataMap (catenoidToFullCircle.symm (headCoeffs a0 b0 a1 c1 at1 ct1))).1) ∧
      Function.Surjective growingExtractionCLM :=
  ⟨growingExtractionCLM.continuous, growingExtractionCLM_opNorm_le,
    growingExtractionCLM_headBdryData_eq_catenoidDataMap, growingExtractionCLM_surjective⟩

end SteklovLean.CatenoidExtractionTopology

end

section AxiomCheck

/-- info: 'SteklovLean.CatenoidExtractionTopology.ModeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ModeL2

/-- info: 'SteklovLean.CatenoidExtractionTopology.BdryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.BdryData

/-- info: 'SteklovLean.CatenoidExtractionTopology.traceCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.traceCoord

/-- info: 'SteklovLean.CatenoidExtractionTopology.normalCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.normalCoord

/-- info: 'SteklovLean.CatenoidExtractionTopology.norm_fst_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.norm_fst_apply_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.norm_snd_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.norm_snd_apply_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.growComb_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growComb_abs_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell0CLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell0CLM

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell1CLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell1CLM

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell2CLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell2CLM

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell0CLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell0CLM_apply

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell1CLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell1CLM_apply

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell2CLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell2CLM_apply

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell0CLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell0CLM_opNorm_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell1CLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell1CLM_opNorm_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.ell2CLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.ell2CLM_opNorm_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_apply

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_opNorm_le

/-- info: 'SteklovLean.CatenoidExtractionTopology.headTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headTrace

/-- info: 'SteklovLean.CatenoidExtractionTopology.headNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headNormal

/-- info: 'SteklovLean.CatenoidExtractionTopology.headBdryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headBdryData

/-- info: 'SteklovLean.CatenoidExtractionTopology.headTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headTrace_zero

/-- info: 'SteklovLean.CatenoidExtractionTopology.headTrace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headTrace_one

/-- info: 'SteklovLean.CatenoidExtractionTopology.headTrace_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headTrace_two

/-- info: 'SteklovLean.CatenoidExtractionTopology.headNormal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headNormal_zero

/-- info: 'SteklovLean.CatenoidExtractionTopology.headNormal_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headNormal_one

/-- info: 'SteklovLean.CatenoidExtractionTopology.headNormal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.headNormal_two

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_headBdryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_headBdryData

/-- info: 'SteklovLean.CatenoidExtractionTopology.catenoidDataMap_headCoeffs_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.catenoidDataMap_headCoeffs_growing

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_headBdryData_eq_catenoidDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_headBdryData_eq_catenoidDataMap

/-- info: 'SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.growingExtractionCLM_surjective

/-- info: 'SteklovLean.CatenoidExtractionTopology.paper1_harmonic_end_expansion_continuous_extraction_and_data_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidExtractionTopology.paper1_harmonic_end_expansion_continuous_extraction_and_data_map

end AxiomCheck
