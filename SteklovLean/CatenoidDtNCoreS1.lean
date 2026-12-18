module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidDtNSymbolIdentification
public import SteklovLean.DenseI32FiniteTruncation

@[expose] public section

/-!
# The catenoid DtN core: bounded `H¹`-extension (row 27) and self-adjointness (row 29)

**Scope, stated before any declaration.**  This module discharges the two S1-cluster reduction
inputs whose geometric content is exactly the `|n|`-symbol identification already proved in
`SteklovLean.CatenoidDtNSymbolIdentification` (`geoS1` is the catenoid waist Dirichlet–Neumann
operator, the boundary Fourier multiplier by `|n| = absN n`):

* **Row 27 (`S1`).**  `geoS1CoreExtensionInput` is a *literal*
  `Paper1Input.Paper1S1ExtensionReductionInput (BoundaryL2 κ) (V1 κ) (B32 κ)` on the genuine
  boundary scale.  Its core map `coreS f = geoS1 (i32 f)` is the normalized DtN restricted to the
  dense `H^{3/2}` boundary core, and the required `H¹`-bound `‖coreS f‖ ≤ C · ‖i32 f‖` is the
  operator-norm estimate of the *bounded* diagonal `|n|`-multiplier `geoS1` — the ΨDO bound "DtN is
  order 1", derived coefficient-by-coefficient from `|n|² ≤ 1 + n²` (this is exactly why `geoS1`
  is a continuous map `H¹ → L²`).  The named bounded extension `geoS1CoreExtensionInput.S1` is
  proved to be `geoS1` itself (`geoS1CoreExtensionInput_S1`).

* **Row 29 (`S1_symm`).**  `geoS1SymmInput` is a *literal*
  `Paper1Input.Paper1S1SymmReductionInput (BoundaryL2 κ) (V1 κ) (B32 κ)`.  Its density `dense_i32`
  is the landed finite-truncation density, and its core symmetry `core_symm` is the *self-adjointness
  of the `|n|`-multiplier*: `⟨emb (i32 f), geoS1 (i32 g)⟩ = ⟨geoS1 (i32 f), emb (i32 g)⟩`.  This is
  proved from the real, even DtN symbol `absN` by a genuine boundary Parseval polarization
  (`cross_inner`), not assumed.  `paper1_S1_symm_of_dense_core` then extends the identity to all of
  `H¹` by continuity.

**LIMITATION (the honest boundary, stated before the results).**  Row 28 (`S1_compat`), the
normalized-conormal core identity `coreS f = i12 (conormal u)` for a harmonic extension `u`, is
**not** discharged here: it requires the interior harmonic-extension carrier `W2` with a genuine
(non-degenerate) Laplacian, trace, and conormal — the 2-D elliptic Dirichlet solve / weak-`W²·²`
regularity deliberately out of scope for the diagonal-symbol identification (cf. the module
docstring of `CatenoidDtNSymbolIdentification` and the rows 2/3 trace/conormal blocker).  Row 28 is
kept `reduction`.  Everything proved here is diagonal-operator content: boundedness and
self-adjointness of the `|n|`-multiplier, which are exactly the two facts the S1 symbol determines.
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace SteklovLean.CatenoidDtNCoreS1

open SteklovLean.GeometricCompactCollarDecomposition
open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.BoundaryCircle.IntrinsicH1
open SteklovLean.DenseI32FiniteTruncation
open SteklovLean.Paper1Input

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-! ## 1. The `H^{3/2}` boundary core inclusion is injective -/

/-- The coefficient-preserving inclusion `i32 : H^{3/2} → H¹` is injective: it preserves every
Fourier coefficient, so equal images force equal coefficient sequences. -/
theorem i32_injective : Function.Injective (i32 : B32 κ → V1 κ) := by
  intro f g h
  refine csf_ext (fun p => ?_)
  have hp := congrArg (fun x => (x).1 p) h
  simpa only [i32_apply_coeff] using hp

/-! ## 2. The boundary `L²` Parseval polarization of the Fourier synthesis -/

omit [Nonempty κ] in
/-- The zero-order coefficient family of a genuine `L²`-carrier element is square-summable. -/
theorem summable_coeff_sq (x : ConjugateSymmetricFiniteHs κ 0) :
    Summable (fun p : κ × ℤ => ‖x.1 p‖ ^ 2) := by
  simpa only [Real.rpow_zero, one_mul] using summable_finiteHs_weight (s := (0 : ℝ)) x.1

/-- Real Fourier synthesis is a boundary isometry: the `L²` norm-square of `synthCLM x` is the
plain `ℓ²` coefficient sum. -/
theorem norm_synthCLM_sq (x : ConjugateSymmetricFiniteHs κ 0) :
    ‖synthCLM x‖ ^ 2 = ∑' p : κ × ℤ, ‖x.1 p‖ ^ 2 := by
  rw [norm_synthCLM, norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  exact tsum_congr (fun p => by rw [Real.rpow_zero, one_mul])

/-- **Boundary Parseval polarization.**  The real boundary `L²` inner product of two Fourier
syntheses is the real part of the `ℓ²` Hermitian coefficient pairing.  Proved by the real
polarization identity `⟨a,b⟩ = (‖a+b‖² - ‖a‖² - ‖b‖²)/2` composed with the coefficient
norm-square isometry `norm_synthCLM_sq`; no coefficient-space inner product instance is used. -/
theorem cross_inner (x y : ConjugateSymmetricFiniteHs κ 0) :
    inner ℝ (synthCLM x) (synthCLM y)
      = ∑' p : κ × ℤ, (conj (x.1 p) * y.1 p).re := by
  have hx := summable_coeff_sq x
  have hy := summable_coeff_sq y
  have hxy : Summable (fun p : κ × ℤ => ‖x.1 p + y.1 p‖ ^ 2) :=
    (summable_coeff_sq (x + y)).congr (fun p => by rw [csf_coeff_add])
  have hpol := norm_add_sq_real (synthCLM x) (synthCLM y)
  have hnormxy : ‖synthCLM x + synthCLM y‖ ^ 2 = ∑' p : κ × ℤ, ‖x.1 p + y.1 p‖ ^ 2 := by
    rw [← map_add, norm_synthCLM_sq]
    exact tsum_congr (fun p => by rw [csf_coeff_add])
  rw [norm_synthCLM_sq x, norm_synthCLM_sq y, hnormxy] at hpol
  have hcoeff : ∀ p : κ × ℤ, ‖x.1 p + y.1 p‖ ^ 2 - ‖x.1 p‖ ^ 2 - ‖y.1 p‖ ^ 2
      = 2 * (conj (x.1 p) * y.1 p).re := by
    intro p
    have h := Complex.normSq_add (x.1 p) (y.1 p)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h,
      Complex.mul_re]
    simp [Complex.normSq]; ring
  have hcombine :
      (∑' p, ‖x.1 p + y.1 p‖ ^ 2) - (∑' p, ‖x.1 p‖ ^ 2) - (∑' p, ‖y.1 p‖ ^ 2)
        = ∑' p : κ × ℤ, 2 * (conj (x.1 p) * y.1 p).re := by
    rw [← Summable.tsum_sub hxy hx, ← Summable.tsum_sub (hxy.sub hx) hy]
    exact tsum_congr hcoeff
  have hml : (∑' p : κ × ℤ, 2 * (conj (x.1 p) * y.1 p).re)
      = 2 * ∑' p : κ × ℤ, (conj (x.1 p) * y.1 p).re := tsum_mul_left
  have hfin : 2 * inner ℝ (synthCLM x) (synthCLM y)
      = 2 * ∑' p : κ × ℤ, (conj (x.1 p) * y.1 p).re := by
    rw [← hml, ← hcombine]; linarith [hpol]
  linarith [hfin]

/-! ## 3. Row 27: the bounded `H¹`-extension of the normalized DtN core -/

/-- The normalized DtN core map on the dense `H^{3/2}` boundary core: `coreS f = geoS1 (i32 f)`,
as an `ℝ`-linear map into boundary `L²`.  It is the restriction of the genuine catenoid waist DtN
operator `geoS1` to the range of `i32`. -/
def coreS : B32 κ →ₗ[ℝ] BoundaryL2 κ :=
  ((geoS1 : V1 κ →L[ℝ] BoundaryL2 κ).comp (i32 : B32 κ →L[ℝ] V1 κ)).toLinearMap

@[simp] theorem coreS_apply (f : B32 κ) : coreS f = geoS1 (i32 f) := rfl

/-- **Row 27 as a literal reduction input.**  The bounded `H¹`-extension data of the normalized
DtN core, on the genuine boundary scale `H = BoundaryL2`, `V = H¹`, `B32 = H^{3/2}`.  The core map
is `geoS1 ∘ i32`, and the `H¹`-bound is the operator-norm estimate of the bounded diagonal
`|n|`-multiplier `geoS1` (the "DtN is order 1" ΨDO bound). -/
def geoS1CoreExtensionInput : Paper1S1ExtensionReductionInput (BoundaryL2 κ) (V1 κ) (B32 κ) where
  i32 := i32
  i32_injective := i32_injective
  dense_i32 := dense_i32
  coreS := coreS
  C := ‖(geoS1 : V1 κ →L[ℝ] BoundaryL2 κ)‖
  coreS_bound := fun f => (geoS1 : V1 κ →L[ℝ] BoundaryL2 κ).le_opNorm (i32 f)

/-- **The constructed bounded extension is exactly the catenoid waist DtN operator `geoS1`.**
The reduction's named `S1` field is `LinearMap.extendOfNorm` of the core; by uniqueness of the
continuous extension it coincides with `geoS1`, since `geoS1` already restricts to the core map on
the dense range. -/
theorem geoS1CoreExtensionInput_S1 :
    (geoS1CoreExtensionInput (κ := κ)).S1 = (geoS1 : V1 κ →L[ℝ] BoundaryL2 κ) :=
  (geoS1CoreExtensionInput (κ := κ)).S1_unique _ (fun _ => rfl)

/-- The core restriction identity: on the dense `H^{3/2}` core the constructed `S1` agrees with the
normalized DtN core `geoS1 (i32 f)`. -/
theorem geoS1CoreExtensionInput_restrict (f : B32 κ) :
    (geoS1CoreExtensionInput (κ := κ)).S1 (i32 f) = geoS1 (i32 f) := by
  rw [geoS1CoreExtensionInput_S1]

/-! ## 4. Row 29: self-adjointness of the normalized DtN core -/

/-- **Self-adjointness of the normalized DtN core on the dense `H^{3/2}` boundary core.**
`⟨emb (i32 f), geoS1 (i32 g)⟩ = ⟨geoS1 (i32 f), emb (i32 g)⟩`.  Both sides are the boundary `L²`
Parseval pairing `∑ |n| · Re(conj f_p · g_p)`: the DtN symbol `absN n = |n|` is real and even, so the
diagonal multiplier is symmetric.  No global symmetry field is assumed. -/
theorem geoS1_core_symm (f g : B32 κ) :
    inner ℝ (emb (i32 f)) (geoS1 (i32 g)) = inner ℝ (geoS1 (i32 f)) (emb (i32 g)) := by
  have hL : inner ℝ (emb (i32 f)) (geoS1 (i32 g))
      = ∑' p : κ × ℤ, (conj ((analysisCLM (emb (i32 f))).1 p)
          * (multCSF absN (by norm_num) absN_bound absN_even (i32 g)).1 p).re := by
    conv_lhs => rw [← synthCLM_analysisCLM (emb (i32 f)), geoS1_synth]
    exact cross_inner _ _
  have hR : inner ℝ (geoS1 (i32 f)) (emb (i32 g))
      = ∑' p : κ × ℤ, (conj ((multCSF absN (by norm_num) absN_bound absN_even (i32 f)).1 p)
          * (analysisCLM (emb (i32 g))).1 p).re := by
    conv_lhs => rw [← synthCLM_analysisCLM (emb (i32 g)), geoS1_synth]
    exact cross_inner _ _
  rw [hL, hR]
  refine tsum_congr (fun p => ?_)
  rw [analysisCLM_emb_i32_coeff, analysisCLM_emb_i32_coeff, multCSF_coeff, multCSF_coeff,
    i32_apply_coeff, i32_apply_coeff]
  rw [map_mul, Complex.conj_ofReal]
  ring_nf

/-- **Row 29 as a literal reduction input.**  The dense-core symmetry data for extending the DtN
self-adjointness from `H^{3/2}` to all of `H¹`.  `emb`/`S1 = geoS1`/`i32` are the genuine boundary
maps, `dense_i32` is the landed density, and `core_symm` is the proved symbol self-adjointness. -/
def geoS1SymmInput : Paper1S1SymmReductionInput (BoundaryL2 κ) (V1 κ) (B32 κ) where
  emb := emb
  S1 := geoS1
  i32 := i32
  dense_i32 := dense_i32
  core_symm := geoS1_core_symm

/-- **The global DtN self-adjointness on `H¹`.**  `⟨emb u, geoS1 v⟩ = ⟨geoS1 u, emb v⟩` for
**every** `u v ∈ H¹`, obtained from the dense-core symmetry by continuity in both variables. -/
theorem geoS1_symm (u v : V1 κ) :
    inner ℝ (emb u) (geoS1 v) = inner ℝ (geoS1 u) (emb v) :=
  paper1_S1_symm_of_dense_core (geoS1SymmInput (κ := κ)) u v

/-! ## 5. Packaged headline: the DtN core is bounded and self-adjoint from the `|n|` symbol -/

/-- **`construct_paper1_DtN_core_bound_and_selfadjointness_from_symbol`.**  From the catenoid DtN
`|n|`-symbol identification, both S1-cluster diagonal facts on the genuine boundary scale:

1. the normalized DtN core is bounded `H^{3/2} → L²`, its bounded `H¹`-extension is exactly the
   catenoid waist DtN operator `geoS1` (row 27);
2. the DtN core is self-adjoint: `⟨emb u, geoS1 v⟩ = ⟨geoS1 u, emb v⟩` for all `u v ∈ H¹` (row 29).

No global `S1`, symmetry, or lower-bound field is assumed; every datum is the diagonal `|n|`
multiplier. -/
theorem construct_paper1_DtN_core_bound_and_selfadjointness_from_symbol :
    (∀ f : B32 κ, (geoS1CoreExtensionInput (κ := κ)).S1 (i32 f) = geoS1 (i32 f)) ∧
      (geoS1CoreExtensionInput (κ := κ)).S1 = (geoS1 : V1 κ →L[ℝ] BoundaryL2 κ) ∧
      (∀ u v : V1 κ, inner ℝ (emb u) (geoS1 v) = inner ℝ (geoS1 u) (emb v)) :=
  ⟨geoS1CoreExtensionInput_restrict, geoS1CoreExtensionInput_S1, geoS1_symm⟩

end SteklovLean.CatenoidDtNCoreS1

section AxiomCheck

/-- info: 'SteklovLean.CatenoidDtNCoreS1.i32_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.i32_injective

/-- info: 'SteklovLean.CatenoidDtNCoreS1.cross_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.cross_inner

/-- info: 'SteklovLean.CatenoidDtNCoreS1.geoS1CoreExtensionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.geoS1CoreExtensionInput

/-- info: 'SteklovLean.CatenoidDtNCoreS1.geoS1CoreExtensionInput_S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.geoS1CoreExtensionInput_S1

/-- info: 'SteklovLean.CatenoidDtNCoreS1.geoS1_core_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.geoS1_core_symm

/-- info: 'SteklovLean.CatenoidDtNCoreS1.geoS1SymmInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.geoS1SymmInput

/-- info: 'SteklovLean.CatenoidDtNCoreS1.geoS1_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.geoS1_symm

/-- info: 'SteklovLean.CatenoidDtNCoreS1.construct_paper1_DtN_core_bound_and_selfadjointness_from_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidDtNCoreS1.construct_paper1_DtN_core_bound_and_selfadjointness_from_symbol

end AxiomCheck
