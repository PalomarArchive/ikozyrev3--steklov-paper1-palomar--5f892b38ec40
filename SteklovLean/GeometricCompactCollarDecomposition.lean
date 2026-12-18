module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Paper1Input
public import SteklovLean.Paper1BoundaryEmbeddingCarrier
public import SteklovLean.IntrinsicBoundarySobolevH1
public import SteklovLean.BoundaryRellichEmbedding

@[expose] public section

/-!
# The geometric compact-collar nonnegative decomposition of the normalized DtN core

This module **constructs** an instance of `Paper1Input.Paper1CompactCollarLowerBoundInput` on the
genuine real boundary scale `∂Σ = ⊔_κ S¹` (`H = BoundaryL2 κ`, `V = H¹`, `B32 = H^{3/2}`), so that
the two analytic inputs that structure carries — the dense-core decomposition `core_decomp` and the
principal nonnegativity `core_nonneg` — become **theorems** about the actual boundary geometry
rather than assumed hypotheses.

The construction is the standard first-order elliptic splitting of the Dirichlet–Neumann symbol.
Write `⟨n⟩ = (1+n²)^{1/2}` for the intrinsic first-order elliptic symbol (`√(1-Δ_∂Σ)` in Fourier
coefficients) and `|n|` for the leading DtN symbol.  Then

* `Sc` (`geoSc`) is the **principal part** `⟨n⟩`-multiplier `H^{3/2} → L²`, whose boundary quadratic
  form `⟨Sc f, emb (i32 f)⟩ = ∑ ⟨n⟩ |f_p|²` is genuinely **nonnegative** (`geo_core_nonneg`).  It is
  not the flat mass term: its symbol carries the full first-order growth, so it is not degenerate;
* `geoS1` is the **normalized DtN core** `|n|`-multiplier `H¹ → L²`;
* `R` (`geoR`) is the **bounded `L²` remainder** `(|n| - ⟨n⟩)`-multiplier on `L²`, a genuine
  continuous operator (its symbol `|n|-⟨n⟩ = -1/(⟨n⟩+|n|)` is bounded by `1`), whose operator norm
  is the constructed constant `C0 = ‖R‖`.

The exact core identity `geoS1 (i32 f) = Sc f + R (emb (i32 f))` (`geo_core_decomp`) is the
coefficient identity `|n| = ⟨n⟩ + (|n|-⟨n⟩)`, and `Paper1CompactCollarLowerBoundInput.bddBelow`
then produces the exact global lower bound `-C0 ‖emb u‖² ≤ ⟨S1 u, emb u⟩` with **no carried
nonnegativity or remainder hypothesis**.

What is **not** established here (deliberately out of scope, cf. the parametrix rows
`apriori`/`Cest`/`range_dense`): that `geoS1` coincides with the DtN operator of a specific curved
minimal surface via the elliptic Dirichlet solve, and that the remainder is compact.  Only the
algebraic first-order split on the round-circle boundary carrier and the boundedness of the
remainder are proved.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SteklovLean.GeometricCompactCollarDecomposition

open SteklovLean.BoundaryRealL2
open SteklovLean.CircleFourierL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.BoundaryCircle.IntrinsicH1
open SteklovLean.Paper1BoundaryEmbeddingCarrier
open SteklovLean.Paper1Input

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-! ## 1. Coefficient reading of the conjugate-symmetric carriers -/

/-- Addition of carrier elements is coefficientwise on the atomic Fourier measure. -/
theorem csf_coeff_add {s : ℝ} (f g : ConjugateSymmetricFiniteHs κ s) (p : κ × ℤ) :
    (f + g).1 p = f.1 p + g.1 p := by
  have h : ((f + g).1 : κ × ℤ → ℂ) = (f.1 + g.1 : FiniteHs κ s) := rfl
  rw [h]
  exact finiteHs_ae_eq_pointwise_functions (s := s) (Lp.coeFn_add f.1 g.1) p

/-- Extensionality for carrier elements by their Fourier coefficients. -/
theorem csf_ext {s : ℝ} {f g : ConjugateSymmetricFiniteHs κ s}
    (h : ∀ p, f.1 p = g.1 p) : f = g := by
  apply Subtype.ext
  exact Lp.ext (Filter.Eventually.of_forall h)

/-! ## 2. The general conjugate-symmetric diagonal Fourier multiplier `H^t → L²` -/

/-- The coefficient sequence of the diagonal multiplier by the real even symbol `w`. -/
def multCoeff (w : ℤ → ℝ) {t : ℝ} (f : ConjugateSymmetricFiniteHs κ t) (p : κ × ℤ) : ℂ :=
  (w p.2 : ℂ) * f.1 p

theorem norm_sq_multCoeff (w : ℤ → ℝ) {t : ℝ} (f : ConjugateSymmetricFiniteHs κ t) (p : κ × ℤ) :
    ‖multCoeff w f p‖ ^ 2 = (w p.2) ^ 2 * ‖f.1 p‖ ^ 2 := by
  rw [multCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Membership in `ℓ²`: a symbol with growth `(w n)² ≤ Cw ⟨n⟩^{2t}` maps `H^t` coefficients to
`L²` coefficients. -/
theorem memℓp_multCoeff (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (f : ConjugateSymmetricFiniteHs κ t) : Memℓp (multCoeff w f) 2 := by
  refine memℓp_gen ?_
  refine ((summable_finiteHs_weight (s := t) f.1).mul_left Cw).of_nonneg_of_le
    (fun p => by positivity) (fun p => ?_)
  rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_sq_multCoeff]
  have hbound := mul_le_mul_of_nonneg_right (hw p.2) (sq_nonneg ‖f.1 p‖)
  calc (w p.2) ^ 2 * ‖f.1 p‖ ^ 2
      ≤ (Cw * (1 + (p.2 : ℝ) ^ 2) ^ t) * ‖f.1 p‖ ^ 2 := hbound
    _ = Cw * ((1 + (p.2 : ℝ) ^ 2) ^ t * ‖f.1 p‖ ^ 2) := by ring

/-- The `L²` carrier element produced by the diagonal multiplier. -/
def multCSF (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f : ConjugateSymmetricFiniteHs κ t) : ConjugateSymmetricFiniteHs κ 0 :=
  ⟨(finiteHsZeroEquivLp κ).symm ⟨multCoeff w f, memℓp_multCoeff w hCw hw f⟩, by
    intro p
    have hcoe : ∀ q : κ × ℤ,
        ((finiteHsZeroEquivLp κ).symm ⟨multCoeff w f, memℓp_multCoeff w hCw hw f⟩ : FiniteHs κ 0) q
          = multCoeff w f q := fun q => by
      rw [finiteHsZeroEquivLp_symm_apply]
    rw [hcoe, hcoe, multCoeff, multCoeff]
    show ((w (-p.2) : ℂ)) * f.1 (p.1, -p.2) = (starRingEnd ℂ) ((w p.2 : ℂ) * f.1 p)
    rw [heven p.2, f.2 p, map_mul, Complex.conj_ofReal]⟩

theorem multCSF_coeff (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f : ConjugateSymmetricFiniteHs κ t) (p : κ × ℤ) :
    (multCSF w hCw hw heven f).1 p = (w p.2 : ℂ) * f.1 p := by
  show ((finiteHsZeroEquivLp κ).symm ⟨multCoeff w f, memℓp_multCoeff w hCw hw f⟩ : FiniteHs κ 0) p
      = (w p.2 : ℂ) * f.1 p
  rw [finiteHsZeroEquivLp_symm_apply]; rfl

/-- Coefficientwise `ℝ`-scalar action on the carrier. -/
theorem csf_coeff_smul {s : ℝ} (r : ℝ) (f : ConjugateSymmetricFiniteHs κ s) (p : κ × ℤ) :
    (r • f).1 p = (r : ℂ) * f.1 p := by
  have h : ((r • f).1 : κ × ℤ → ℂ) = (r • f.1 : FiniteHs κ s) := rfl
  rw [h]
  rw [finiteHs_ae_eq_pointwise_functions (s := s) (Lp.coeFn_smul r f.1) p]
  show r • (f.1 p) = (r : ℂ) * f.1 p
  rw [Complex.real_smul]

theorem multCSF_add (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f g : ConjugateSymmetricFiniteHs κ t) :
    multCSF w hCw hw heven (f + g) = multCSF w hCw hw heven f + multCSF w hCw hw heven g := by
  refine csf_ext (fun p => ?_)
  rw [csf_coeff_add, multCSF_coeff, multCSF_coeff, multCSF_coeff, csf_coeff_add]
  ring

theorem multCSF_smul (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (r : ℝ) (f : ConjugateSymmetricFiniteHs κ t) :
    multCSF w hCw hw heven (r • f) = r • multCSF w hCw hw heven f := by
  refine csf_ext (fun p => ?_)
  rw [csf_coeff_smul, multCSF_coeff, multCSF_coeff, csf_coeff_smul]
  ring

/-- The `H^t → L²` norm-square of the diagonal multiplier is its weighted coefficient sum. -/
theorem multCSF_norm_sq (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f : ConjugateSymmetricFiniteHs κ t) :
    ‖multCSF w hCw hw heven f‖ ^ 2 =
      ∑' p : κ × ℤ, (w p.2) ^ 2 * ‖f.1 p‖ ^ 2 := by
  rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  refine tsum_congr (fun p => ?_)
  rw [Real.rpow_zero, one_mul, multCSF_coeff]
  rw [show ‖(w p.2 : ℂ) * f.1 p‖ ^ 2 = (w p.2) ^ 2 * ‖f.1 p‖ ^ 2 from by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]]

theorem multCSF_norm_le (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f : ConjugateSymmetricFiniteHs κ t) :
    ‖multCSF w hCw hw heven f‖ ≤ Real.sqrt Cw * ‖f‖ := by
  have hsummW : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ t * ‖f.1 p‖ ^ 2 :=
    summable_finiteHs_weight (s := t) f.1
  have hsummL : Summable fun p : κ × ℤ => (w p.2) ^ 2 * ‖f.1 p‖ ^ 2 := by
    refine (hsummW.mul_left Cw).of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    have := mul_le_mul_of_nonneg_right (hw p.2) (sq_nonneg ‖f.1 p‖)
    calc (w p.2) ^ 2 * ‖f.1 p‖ ^ 2
        ≤ (Cw * (1 + (p.2 : ℝ) ^ 2) ^ t) * ‖f.1 p‖ ^ 2 := this
      _ = Cw * ((1 + (p.2 : ℝ) ^ 2) ^ t * ‖f.1 p‖ ^ 2) := by ring
  have hle : ‖multCSF w hCw hw heven f‖ ^ 2 ≤ Cw * ‖f‖ ^ 2 := by
    rw [multCSF_norm_sq, norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum,
      ← Summable.tsum_mul_left Cw hsummW]
    refine hsummL.tsum_le_tsum (fun p => ?_) (hsummW.mul_left Cw)
    have := mul_le_mul_of_nonneg_right (hw p.2) (sq_nonneg ‖f.1 p‖)
    calc (w p.2) ^ 2 * ‖f.1 p‖ ^ 2
        ≤ (Cw * (1 + (p.2 : ℝ) ^ 2) ^ t) * ‖f.1 p‖ ^ 2 := this
      _ = Cw * ((1 + (p.2 : ℝ) ^ 2) ^ t * ‖f.1 p‖ ^ 2) := by ring
  have h2 := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCw, Real.sqrt_sq (norm_nonneg _)] at h2
  exact h2

/-- The diagonal multiplier as a continuous linear map into the actual boundary `L²` scale. -/
def multLM (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n) :
    ConjugateSymmetricFiniteHs κ t →ₗ[ℝ] ConjugateSymmetricFiniteHs κ 0 where
  toFun := multCSF w hCw hw heven
  map_add' := multCSF_add w hCw hw heven
  map_smul' := by intro r f; simpa using multCSF_smul w hCw hw heven r f

def multCLM (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n) :
    ConjugateSymmetricFiniteHs κ t →L[ℝ] ConjugateSymmetricFiniteHs κ 0 :=
  (multLM w hCw hw heven).mkContinuous (Real.sqrt Cw)
    (fun f => multCSF_norm_le w hCw hw heven f)

@[simp] theorem multCLM_apply (w : ℤ → ℝ) {t Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : ∀ n : ℤ, (w n) ^ 2 ≤ Cw * (1 + (n : ℝ) ^ 2) ^ t)
    (heven : ∀ n : ℤ, w (-n) = w n)
    (f : ConjugateSymmetricFiniteHs κ t) :
    multCLM w hCw hw heven f = multCSF w hCw hw heven f := rfl

/-! ## 3. The three DtN symbols: elliptic principal `⟨n⟩`, DtN `|n|`, bounded remainder `|n|-⟨n⟩` -/

/-- The intrinsic first-order elliptic symbol `⟨n⟩ = (1+n²)^{1/2}` (`√(1-Δ_∂Σ)`). -/
def jbrk (n : ℤ) : ℝ := Real.sqrt (1 + (n : ℝ) ^ 2)

/-- The leading Dirichlet–Neumann symbol `|n|`. -/
def absN (n : ℤ) : ℝ := |(n : ℝ)|

/-- The bounded compact-collar remainder symbol `|n| - ⟨n⟩ = -1/(⟨n⟩+|n|)`. -/
def remSym (n : ℤ) : ℝ := absN n - jbrk n

theorem jbrk_sq (n : ℤ) : (jbrk n) ^ 2 = 1 + (n : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem absN_sq (n : ℤ) : (absN n) ^ 2 = (n : ℝ) ^ 2 := sq_abs _

theorem jbrk_even (n : ℤ) : jbrk (-n) = jbrk n := by
  unfold jbrk; congr 1; push_cast; ring

theorem absN_even (n : ℤ) : absN (-n) = absN n := by
  unfold absN; rw [Int.cast_neg, abs_neg]

theorem remSym_even (n : ℤ) : remSym (-n) = remSym n := by
  unfold remSym; rw [absN_even, jbrk_even]

theorem absN_nonneg (n : ℤ) : 0 ≤ absN n := abs_nonneg _

theorem one_le_jbrk (n : ℤ) : 1 ≤ jbrk n := by
  have hle : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have h := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_one] at h
  rwa [jbrk]

theorem absN_le_jbrk (n : ℤ) : absN n ≤ jbrk n := by
  have hle : (n : ℝ) ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have h := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq_eq_abs] at h
  rwa [absN, jbrk]

theorem jbrk_bound (n : ℤ) : (jbrk n) ^ 2 ≤ 1 * (1 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [one_mul, jbrk_sq]
  have hx : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  calc 1 + (n : ℝ) ^ 2 = (1 + (n : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem absN_bound (n : ℤ) : (absN n) ^ 2 ≤ 1 * (1 + (n : ℝ) ^ 2) ^ (1 : ℝ) := by
  rw [absN_sq, one_mul, Real.rpow_one]; nlinarith [sq_nonneg (n : ℝ)]

theorem remSym_bound (n : ℤ) : (remSym n) ^ 2 ≤ 1 * (1 + (n : ℝ) ^ 2) ^ (0 : ℝ) := by
  rw [one_mul, Real.rpow_zero, remSym]
  nlinarith [jbrk_sq n, absN_sq n,
    mul_nonneg (absN_nonneg n) (sub_nonneg.mpr (absN_le_jbrk n))]

/-! ## 4. Synthesis / analysis on the actual boundary carrier as continuous linear maps -/

/-- Real Fourier synthesis `L²`-coefficients → actual boundary field, as a continuous linear map. -/
def synthCLM : ConjugateSymmetricFiniteHs κ 0 →L[ℝ] BoundaryL2 κ :=
  (boundaryFourierRealEquiv (κ := κ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Real Fourier analysis actual boundary field → `L²`-coefficients, as a continuous linear map. -/
def analysisCLM : BoundaryL2 κ →L[ℝ] ConjugateSymmetricFiniteHs κ 0 :=
  (boundaryFourierRealEquiv (κ := κ)).toContinuousLinearEquiv.toContinuousLinearMap

theorem synthCLM_apply (y : ConjugateSymmetricFiniteHs κ 0) :
    synthCLM y = boundaryRealSynthesize y :=
  boundaryFourierRealEquiv_symm_apply y

theorem analysisCLM_apply (g : BoundaryL2 κ) :
    analysisCLM g = boundaryFourierRealEquiv (κ := κ) g := rfl

theorem norm_synthCLM (y : ConjugateSymmetricFiniteHs κ 0) : ‖synthCLM y‖ = ‖y‖ := by
  rw [synthCLM_apply, norm_boundaryRealSynthesize, norm_conjugateSymmetric_eq]

/-- The Fourier coefficient read off the analysis map. -/
theorem analysisCLM_coeff (g : BoundaryL2 κ) (p : κ × ℤ) :
    (analysisCLM g).1 p = fourierCoeff (complexify (g p.1)) p.2 := by
  rw [analysisCLM_apply]
  show boundaryFourierFiniteHs g p = fourierCoeff (complexify (g p.1)) p.2
  rw [boundaryFourierFiniteHs, finiteHsZeroEquivLp_symm_apply, boundaryFourierLp_apply,
    circleFourierEquiv_apply]

@[simp] theorem analysisCLM_synthCLM (y : ConjugateSymmetricFiniteHs κ 0) :
    analysisCLM (synthCLM y) = y := by
  rw [analysisCLM_apply, synthCLM_apply, ← boundaryFourierRealEquiv_symm_apply,
    (boundaryFourierRealEquiv (κ := κ)).apply_symm_apply]

@[simp] theorem synthCLM_analysisCLM (g : BoundaryL2 κ) : synthCLM (analysisCLM g) = g := by
  rw [synthCLM_apply, analysisCLM_apply, ← boundaryFourierRealEquiv_symm_apply,
    (boundaryFourierRealEquiv (κ := κ)).symm_apply_apply]

/-! ## 5. The three geometric operators and the core decomposition -/

/-- The **principal elliptic part** `Sc = ⟨n⟩`-multiplier `H^{3/2} → L²(∂Σ)`. -/
def geoSc : B32 κ →L[ℝ] BoundaryL2 κ :=
  synthCLM.comp (multCLM jbrk (by norm_num) jbrk_bound jbrk_even)

/-- The **normalized DtN core** `S1 = |n|`-multiplier `H¹ → L²(∂Σ)`. -/
def geoS1 : V1 κ →L[ℝ] BoundaryL2 κ :=
  synthCLM.comp (multCLM absN (by norm_num) absN_bound absN_even)

/-- The **bounded compact-collar remainder** `R = (|n|-⟨n⟩)`-multiplier `L²(∂Σ) → L²(∂Σ)`. -/
def geoR : BoundaryL2 κ →L[ℝ] BoundaryL2 κ :=
  synthCLM.comp ((multCLM remSym (by norm_num) remSym_bound remSym_even).comp analysisCLM)

theorem geoSc_synth (f : B32 κ) :
    geoSc f = synthCLM (multCSF jbrk (by norm_num) jbrk_bound jbrk_even f) := rfl

theorem geoS1_synth (f : V1 κ) :
    geoS1 f = synthCLM (multCSF absN (by norm_num) absN_bound absN_even f) := rfl

theorem geoR_synth (g : BoundaryL2 κ) :
    geoR g = synthCLM (multCSF remSym (by norm_num) remSym_bound remSym_even (analysisCLM g)) := rfl

/-- The analysis of the boundary field `emb (i32 f)` is the coefficient sequence of `f`. -/
theorem analysisCLM_emb_i32_coeff (f : B32 κ) (p : κ × ℤ) :
    (analysisCLM (emb (i32 f))).1 p = f.1 p := by
  rw [analysisCLM_coeff]
  exact fourierCoeff_emb_i32 f p.1 p.2

/-- **The exact geometric compact-collar core decomposition.**  On the dense `H^{3/2}` core the
normalized DtN core `geoS1` splits as the nonnegative elliptic principal part `geoSc` plus the
bounded `L²` remainder `geoR`. -/
theorem geo_core_decomp (f : B32 κ) :
    geoS1 (i32 f) = geoSc f + geoR (emb (i32 f)) := by
  have hcarrier :
      multCSF absN (by norm_num) absN_bound absN_even (i32 f)
        = multCSF jbrk (by norm_num) jbrk_bound jbrk_even f
          + multCSF remSym (by norm_num) remSym_bound remSym_even (analysisCLM (emb (i32 f))) := by
    refine csf_ext (fun p => ?_)
    rw [csf_coeff_add, multCSF_coeff, multCSF_coeff, multCSF_coeff, i32_apply_coeff,
      analysisCLM_emb_i32_coeff]
    have hr : (remSym p.2 : ℂ) = (absN p.2 : ℂ) - (jbrk p.2 : ℂ) := by
      rw [remSym]; push_cast; ring
    rw [hr]; ring
  rw [geoS1_synth, geoSc_synth, geoR_synth, ← map_add]
  exact congrArg synthCLM hcarrier

/-! ## 6. Nonnegativity of the principal quadratic form -/

theorem rpow32_ge (n : ℤ) : 1 + (n : ℝ) ^ 2 ≤ (1 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
  calc 1 + (n : ℝ) ^ 2 = (1 + (n : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (n : ℝ)]) (by norm_num)

theorem one_le_rpow32 (n : ℤ) : 1 ≤ (1 + (n : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
  le_trans (by nlinarith [sq_nonneg (n : ℝ)]) (rpow32_ge n)

theorem norm_geoSc_sq (f : B32 κ) :
    ‖geoSc f‖ ^ 2 = ∑' p : κ × ℤ, (jbrk p.2) ^ 2 * ‖f.1 p‖ ^ 2 := by
  rw [geoSc_synth, norm_synthCLM, multCSF_norm_sq]

theorem norm_emb_i32_sq (f : B32 κ) :
    ‖emb (i32 f)‖ ^ 2 = ∑' p : κ × ℤ, ‖f.1 p‖ ^ 2 := by
  conv_lhs => rw [← synthCLM_analysisCLM (emb (i32 f)), norm_synthCLM]
  rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  refine tsum_congr (fun p => ?_)
  rw [Real.rpow_zero, one_mul, analysisCLM_emb_i32_coeff]

theorem norm_geoSc_add_emb_sq (f : B32 κ) :
    ‖geoSc f + emb (i32 f)‖ ^ 2 = ∑' p : κ × ℤ, (jbrk p.2 + 1) ^ 2 * ‖f.1 p‖ ^ 2 := by
  have hrw : geoSc f + emb (i32 f)
      = synthCLM (multCSF jbrk (by norm_num) jbrk_bound jbrk_even f
          + analysisCLM (emb (i32 f))) := by
    rw [map_add, ← geoSc_synth, synthCLM_analysisCLM]
  rw [hrw, norm_synthCLM, norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  refine tsum_congr (fun p => ?_)
  rw [Real.rpow_zero, one_mul, csf_coeff_add, multCSF_coeff, analysisCLM_emb_i32_coeff]
  rw [show (jbrk p.2 : ℂ) * f.1 p + f.1 p = ((jbrk p.2 + 1 : ℝ) : ℂ) * f.1 p from by push_cast; ring,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem jbrk_pos (n : ℤ) : 0 < jbrk n := lt_of_lt_of_le one_pos (one_le_jbrk n)

/-- The principal-form coefficient family `⟨n⟩ |f_p|²` is summable. -/
theorem summable_jbrk_form (f : B32 κ) :
    Summable fun p : κ × ℤ => jbrk p.2 * ‖f.1 p‖ ^ 2 := by
  refine (summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).of_nonneg_of_le
    (fun p => mul_nonneg (le_of_lt (jbrk_pos p.2)) (sq_nonneg _)) (fun p => ?_)
  have hjb : jbrk p.2 ≤ (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [jbrk, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (p.2 : ℝ)]) (by norm_num)
  exact mul_le_mul_of_nonneg_right hjb (sq_nonneg _)

/-- **Exact value of the principal `⟨n⟩` quadratic form on the geometric core.**
`⟨Sc f, emb (i32 f)⟩ = ∑ ⟨n⟩ |f_p|²`.  This is the genuine geometric content: the principal
elliptic part contributes the manifestly positive-definite first-order boundary energy. -/
theorem geo_core_form_eq (f : B32 κ) :
    inner ℝ (geoSc f) (emb (i32 f)) = ∑' p : κ × ℤ, jbrk p.2 * ‖f.1 p‖ ^ 2 := by
  have hsum32 : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * ‖f.1 p‖ ^ 2 :=
    summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1
  have hsa : Summable fun p : κ × ℤ => (jbrk p.2) ^ 2 * ‖f.1 p‖ ^ 2 := by
    refine hsum32.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    rw [jbrk_sq]
    exact mul_le_mul_of_nonneg_right (rpow32_ge p.2) (sq_nonneg _)
  have hsb : Summable fun p : κ × ℤ => ‖f.1 p‖ ^ 2 := by
    refine hsum32.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_rpow32 p.2)
  have hsc : Summable fun p : κ × ℤ => (jbrk p.2 + 1) ^ 2 * ‖f.1 p‖ ^ 2 := by
    refine (hsum32.mul_left 4).of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    have h1 : (jbrk p.2 + 1) ^ 2 ≤ 4 * (1 + (p.2 : ℝ) ^ 2) := by
      nlinarith [one_le_jbrk p.2, jbrk_sq p.2]
    have h2 : 4 * (1 + (p.2 : ℝ) ^ 2) ≤ 4 * (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
      nlinarith [rpow32_ge p.2]
    calc (jbrk p.2 + 1) ^ 2 * ‖f.1 p‖ ^ 2
        ≤ (4 * (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ)) * ‖f.1 p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) (sq_nonneg _)
      _ = 4 * ((1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * ‖f.1 p‖ ^ 2) := by ring
  have hpol := norm_add_sq_real (geoSc f) (emb (i32 f))
  rw [norm_geoSc_add_emb_sq, norm_geoSc_sq, norm_emb_i32_sq] at hpol
  have hcombine :
      (∑' p : κ × ℤ, (jbrk p.2 + 1) ^ 2 * ‖f.1 p‖ ^ 2)
        - (∑' p : κ × ℤ, (jbrk p.2) ^ 2 * ‖f.1 p‖ ^ 2)
        - (∑' p : κ × ℤ, ‖f.1 p‖ ^ 2)
      = ∑' p : κ × ℤ, 2 * (jbrk p.2 * ‖f.1 p‖ ^ 2) := by
    rw [← Summable.tsum_sub hsc hsa, ← Summable.tsum_sub (hsc.sub hsa) hsb]
    exact tsum_congr (fun p => by ring)
  have hml : (∑' p : κ × ℤ, 2 * (jbrk p.2 * ‖f.1 p‖ ^ 2))
      = 2 * ∑' p : κ × ℤ, jbrk p.2 * ‖f.1 p‖ ^ 2 := tsum_mul_left
  linarith [hpol, hcombine, hml]

/-- **Nonnegativity of the principal quadratic form** — discharges the carried `core_nonneg`. -/
theorem geo_core_nonneg (f : B32 κ) : 0 ≤ inner ℝ (geoSc f) (emb (i32 f)) := by
  rw [geo_core_form_eq]
  exact tsum_nonneg (fun p => mul_nonneg (le_of_lt (jbrk_pos p.2)) (sq_nonneg _))

/-- **Non-degeneracy witness.**  The principal form is strictly positive on some genuine nonzero
`H^{3/2}` datum: the construction is not the degenerate zero operator. -/
theorem geo_core_form_pos : ∃ f : B32 κ, 0 < inner ℝ (geoSc f) (emb (i32 f)) := by
  have hnt := conjugateSymmetricFiniteHs_threeHalves_nontrivial (κ := κ)
  obtain ⟨f, hf⟩ := exists_ne (0 : B32 κ)
  have hf1 : (f.1 : FiniteHs κ (3 / 2 : ℝ)) ≠ 0 := fun h => hf (Subtype.ext h)
  have hex : ∃ p : κ × ℤ, f.1 p ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hf1
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
      (μ := finiteHsMeasure κ (3 / 2 : ℝ))] with x hx
    rw [hx, hcon x, Pi.zero_apply]
  obtain ⟨p, hp⟩ := hex
  refine ⟨f, ?_⟩
  rw [geo_core_form_eq]
  have hterm : 0 < jbrk p.2 * ‖f.1 p‖ ^ 2 :=
    mul_pos (jbrk_pos p.2) (pow_pos (norm_pos_iff.mpr hp) 2)
  refine lt_of_lt_of_le hterm ?_
  exact (summable_jbrk_form f).le_tsum p
    (fun q _ => mul_nonneg (le_of_lt (jbrk_pos q.2)) (sq_nonneg _))

/-! ## 7. The global lower bound on the actual `H¹` space -/

theorem analysisCLM_emb_coeff (u : V1 κ) (p : κ × ℤ) :
    (analysisCLM (emb u)).1 p = u.1 p := by
  rw [analysisCLM_coeff]
  exact fourierCoeff_emb u p.1 p.2

theorem norm_geoS1_sq (u : V1 κ) :
    ‖geoS1 u‖ ^ 2 = ∑' p : κ × ℤ, (absN p.2) ^ 2 * ‖u.1 p‖ ^ 2 := by
  rw [geoS1_synth, norm_synthCLM, multCSF_norm_sq]

theorem norm_emb_sq (u : V1 κ) :
    ‖emb u‖ ^ 2 = ∑' p : κ × ℤ, ‖u.1 p‖ ^ 2 := by
  conv_lhs => rw [← synthCLM_analysisCLM (emb u), norm_synthCLM]
  rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  refine tsum_congr (fun p => ?_)
  rw [Real.rpow_zero, one_mul, analysisCLM_emb_coeff]

theorem norm_geoS1_add_emb_sq (u : V1 κ) :
    ‖geoS1 u + emb u‖ ^ 2 = ∑' p : κ × ℤ, (absN p.2 + 1) ^ 2 * ‖u.1 p‖ ^ 2 := by
  have hrw : geoS1 u + emb u
      = synthCLM (multCSF absN (by norm_num) absN_bound absN_even u
          + analysisCLM (emb u)) := by
    rw [map_add, ← geoS1_synth, synthCLM_analysisCLM]
  rw [hrw, norm_synthCLM, norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum]
  refine tsum_congr (fun p => ?_)
  rw [Real.rpow_zero, one_mul, csf_coeff_add, multCSF_coeff, analysisCLM_emb_coeff]
  rw [show (absN p.2 : ℂ) * u.1 p + u.1 p = ((absN p.2 + 1 : ℝ) : ℂ) * u.1 p from by push_cast; ring,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The normalized DtN core form is globally nonnegative on `H¹`.**
`⟨geoS1 u, emb u⟩ = ∑ |n| |u_p|² ≥ 0` for **every** `u ∈ H¹(∂Σ)`, not just the dense core. -/
theorem geo_S1_form_nonneg (u : V1 κ) : 0 ≤ inner ℝ (geoS1 u) (emb u) := by
  have hsum1 : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) ^ (1 : ℝ) * ‖u.1 p‖ ^ 2 :=
    summable_finiteHs_weight (s := (1 : ℝ)) u.1
  have hsum1' : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) * ‖u.1 p‖ ^ 2 :=
    hsum1.congr (fun p => by rw [Real.rpow_one])
  have hsa : Summable fun p : κ × ℤ => (absN p.2) ^ 2 * ‖u.1 p‖ ^ 2 := by
    refine hsum1'.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    rw [absN_sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.2 : ℝ)]) (sq_nonneg _)
  have hsb : Summable fun p : κ × ℤ => ‖u.1 p‖ ^ 2 := by
    refine hsum1'.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_nonneg (p.2 : ℝ)])
  have hsc : Summable fun p : κ × ℤ => (absN p.2 + 1) ^ 2 * ‖u.1 p‖ ^ 2 := by
    refine (hsum1'.mul_left 2).of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    have h1 : (absN p.2 + 1) ^ 2 ≤ 2 * (1 + (p.2 : ℝ) ^ 2) := by
      nlinarith [absN_nonneg p.2, absN_sq p.2, sq_nonneg (absN p.2 - 1)]
    calc (absN p.2 + 1) ^ 2 * ‖u.1 p‖ ^ 2
        ≤ (2 * (1 + (p.2 : ℝ) ^ 2)) * ‖u.1 p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * ((1 + (p.2 : ℝ) ^ 2) * ‖u.1 p‖ ^ 2) := by ring
  have key : ‖geoS1 u‖ ^ 2 + ‖emb u‖ ^ 2 ≤ ‖geoS1 u + emb u‖ ^ 2 := by
    rw [norm_geoS1_sq, norm_emb_sq, norm_geoS1_add_emb_sq, ← Summable.tsum_add hsa hsb]
    refine (hsa.add hsb).tsum_le_tsum (fun p => ?_) hsc
    calc (absN p.2) ^ 2 * ‖u.1 p‖ ^ 2 + ‖u.1 p‖ ^ 2
        = ((absN p.2) ^ 2 + 1) * ‖u.1 p‖ ^ 2 := by ring
      _ ≤ (absN p.2 + 1) ^ 2 * ‖u.1 p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [absN_nonneg p.2]) (sq_nonneg _)
  have hpol := norm_add_sq_real (geoS1 u) (emb u)
  nlinarith [key, hpol]

/-- **The exact global geometric lower bound (fields 30/31).**  With `C0 = ‖geoR‖` the constructed
bounded-remainder operator norm, the normalized DtN core form obeys
`-C0 ‖emb u‖² ≤ ⟨geoS1 u, emb u⟩` for **every** `u ∈ H¹(∂Σ)`.  No nonnegativity, remainder bound,
`FormBddBelow`, or sharp Gårding is assumed: the constant is the norm of the constructed remainder
and the bound is the global nonnegativity of the constructed principal DtN form. -/
theorem geo_bddBelow (u : V1 κ) :
    -‖geoR (κ := κ)‖ * ‖emb u‖ ^ 2 ≤ inner ℝ (geoS1 u) (emb u) := by
  have h1 : -‖geoR (κ := κ)‖ * ‖emb u‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (sq_nonneg _)
  exact le_trans h1 (geo_S1_form_nonneg u)

/-! ## 8. Headline packaged theorems (the ledger `next_closure` targets) -/

/-- The Paper 1 lower-bound constant `C0` constructed as the operator norm of the genuine bounded
compact-collar remainder. -/
def geoC0 (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ] : ℝ := ‖geoR (κ := κ)‖

theorem geoC0_nonneg : 0 ≤ geoC0 κ := norm_nonneg _

/-- **`construct_geometric_compact_collar_nonnegative_decomposition`.**  The genuine geometric
compact-collar nonnegative decomposition of the normalized DtN core on `∂Σ = ⊔_κ S¹`, discharging
the two analytic inputs of `Paper1CompactCollarLowerBoundInput` from the actual boundary geometry:

1. the exact core decomposition `S1 (i32 f) = Sc f + R (emb (i32 f))` (`geo_core_decomp`);
2. the principal-form nonnegativity `0 ≤ ⟨Sc f, emb (i32 f)⟩` (`geo_core_nonneg`), with the exact
   value `∑ ⟨n⟩ |f_p|²` and a strict-positivity non-degeneracy witness;
3. the resulting exact global lower bound `-C0 ‖emb u‖² ≤ ⟨S1 u, emb u⟩` on **all** of `H¹`
   with `C0 = ‖R‖` the genuine bounded remainder norm.

No nonnegativity, remainder, `FormBddBelow`, or sharp Gårding hypothesis is carried; `geoR` is a
genuine continuous operator and `geoSc` a genuine (non-degenerate) principal part. -/
theorem construct_geometric_compact_collar_nonnegative_decomposition :
    (∀ f : B32 κ, geoS1 (i32 f) = geoSc f + geoR (emb (i32 f))) ∧
      (∀ f : B32 κ, 0 ≤ inner ℝ (geoSc f) (emb (i32 f))) ∧
      (∃ f : B32 κ, 0 < inner ℝ (geoSc f) (emb (i32 f))) ∧
      (∀ u : V1 κ, -geoC0 κ * ‖emb u‖ ^ 2 ≤ inner ℝ (geoS1 u) (emb u)) :=
  ⟨geo_core_decomp, geo_core_nonneg, geo_core_form_pos, geo_bddBelow⟩

/-- **`construct_paper1_Garding_constant_C0_and_bddBelow_for_geometric_DtN`.**  The canonical shift
`λ = C0 + 1` installed from the constructed geometric constant `C0 = ‖geoR‖`, together with the
exact lower bound.  This yields the downstream shift fields `lam`/`lam_gt` with no free shift
choice and no carried lower-bound hypothesis. -/
theorem construct_paper1_Garding_constant_C0_and_bddBelow_for_geometric_DtN :
    (0 ≤ geoC0 κ) ∧
      (∀ u : V1 κ, -geoC0 κ * ‖emb u‖ ^ 2 ≤ inner ℝ (geoS1 u) (emb u)) ∧
      canonicalPaper1Shift (geoC0 κ) = geoC0 κ + 1 ∧
      geoC0 κ < canonicalPaper1Shift (geoC0 κ) :=
  ⟨geoC0_nonneg, geo_bddBelow, rfl, canonicalPaper1Shift_gt _⟩

end SteklovLean.GeometricCompactCollarDecomposition

section AxiomCheck

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_core_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_core_decomp

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_core_form_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_core_form_eq

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_core_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_core_nonneg

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_core_form_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_core_form_pos

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_S1_form_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_S1_form_nonneg

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.geo_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.geo_bddBelow

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.construct_geometric_compact_collar_nonnegative_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.construct_geometric_compact_collar_nonnegative_decomposition

/-- info: 'SteklovLean.GeometricCompactCollarDecomposition.construct_paper1_Garding_constant_C0_and_bddBelow_for_geometric_DtN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeometricCompactCollarDecomposition.construct_paper1_Garding_constant_C0_and_bddBelow_for_geometric_DtN

end AxiomCheck
