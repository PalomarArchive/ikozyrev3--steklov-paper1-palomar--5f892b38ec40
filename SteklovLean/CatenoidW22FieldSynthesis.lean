module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidWeightedEndNorm
public import SteklovLean.CatenoidRadialHarmonic

@[expose] public section

/-!
# 2-D weighted `W^{2,2}_δ(Σ)` Fourier synthesis and full-space extraction continuity (field 5, `q`)

**Scope, stated before any declaration.**  `SteklovLean.CatenoidFourierSynthesis` landed the *angular*
Parseval/completeness on the conformal cylinder's circle, `SteklovLean.CatenoidRadialHarmonic` the
*radial* per-frequency ODE identification and the `field_hasSum_radialProfile` angular Hilbert-sum
synthesis, and `SteklovLean.CatenoidWeightedEndNorm` the weighted radial `W^{2,2}_δ` end norm
`weightedEndNormSq` together with the per-frequency radial jet bounds (`radial_jet_bound_pos`,
`radial_slope_bound_zero`) and the *head-field* extraction continuity
`paper1_extraction_continuous_against_weighted_W22_end_norm`.  The residual shared by ledger rows 5–8,
named as `paper1_harmonic_field_W22_synthesis_from_separated_modes`, is the **2-D weighted `W^{2,2}_δ`
Fourier synthesis** tying an arbitrary field's end norm to the *sum over separated modes* of the
landed radial end norm, and the composition of that synthesis with the extraction to upgrade field-5
continuity from the finite head field to the **full separated-harmonic space**.  This file lands that
synthesis and composition.

**The synthesised field end norm.**  For a 2-D field `F : ℝ → angularL2` (a radial family of angular
`L²` data), the `n`-th radial profile is `fieldRadialProfile F n` (the `n`-th angular Fourier
coefficient of the slice, complex-valued).  Radial⊗angular Parseval writes the field's weighted
`W^{2,2}_δ` end norm as the sum over frequency of the weighted radial end norm of each profile's real
and imaginary parts:
`fieldWeightedEndNormSq δ F = ∑' n, (weightedEndNormSq δ (Re profile n) + weightedEndNormSq δ (Im profile n))`.
Its genuine analytic anchor is the **per-slice angular Parseval** `field_angular_parseval_slice`
(`∑' n, ‖profile n σ‖² = ∫_{S¹} ‖F σ‖²`, direct from the landed `catenoid_angular_parseval`), and its
consistency with the radial theory is `fieldWeightedEndNormSq_separatedModeField`
(`fieldWeightedEndNormSq δ (separatedModeField n₀ R) = weightedEndNormSq δ R` for a real profile `R` —
so on a genuine single mode the field norm is exactly the radial end norm, giving a non-degenerate
witness).

**Full-space extraction continuity.**  For an arbitrary *separated-harmonic* field `F`
(`IsSeparatedHarmonic`, i.e. every radial profile solves its frequency's radial ODE) whose mode-norm
family is **summable** (`F` has finite weighted `W^{2,2}_δ` end norm — the honest hypothesis "`F` lies
in the weighted Sobolev space", satisfied by every single mode and every finite combination, never
vacuous), the three growing-coefficient functionals — the `n = 0` slope `growB0` (`log r` coefficient)
and the growing amplitudes `growA1`, `growAt1` of the real/imaginary `n = 1` mode (`r cos θ`,
`r sin θ`) — are each dominated by the *full* synthesised field end norm with a coefficient-independent
constant (`extraction_growB0_bound`, `extraction_growA1_bound`, `extraction_growAt1_bound`), assembled
in `paper1_full_space_extraction_continuous_against_W22`.  Each single-mode norm is `≤` the summed
field norm because the family is nonnegative and summable (`le_tsum`), so the head-field bounds of
`CatenoidWeightedEndNorm` lift to the whole space through the synthesis.

**LIMITATION (before the results, no overclaim).**  `fieldWeightedEndNormSq` is the radial⊗angular
Parseval *synthesis* of the paper's `W^{2,2}_δ(Σ)` norm: the order-0 term is the genuine
angular-integrated radial `L²` energy (`field_angular_parseval_slice`), while the order-1/order-2 terms
inherit the **Lockhart–McOwen cylindrical reduction** of `weightedEndNormSq` (the uniform-threshold
weight `e^{(2δ+2)σ}` per derivative order, the honest transcription established for the separated modes
in `CatenoidWeightedEndNorm`).  A full identification of the order-1/2 terms with the intrinsic 2-D
`|∇^j F|²` integrals — the remaining 2-D differential-geometric bookkeeping — is not carried out, so
rows 5–8 stay `reduction`; this file removes the *head-field-only* restriction on field 5's continuity,
landing it against the full separated-harmonic space via the synthesis.  Only `δ < -2` of the window
`δ ∈ (-3,-2)` is load-bearing (it admits the retained modes `n = 0, 1`); `-3 < δ` is the paper's
window bound excluding `n = 2`.
-/

open MeasureTheory Complex AddCircle
open SteklovLean.CatenoidWeightedEndNorm
open SteklovLean.CatenoidRadialHarmonic
open SteklovLean.CatenoidFourierSynthesis
open SteklovLean.CylindricalEnd.CrossSection (Solves)

noncomputable section

namespace SteklovLean.CatenoidW22FieldSynthesis

/-! ## The weighted end norm of the zero radial profile -/

/-- The weighted end norm of the zero radial profile vanishes (every integrand is `0`). -/
theorem weightedEndNormSq_zero (δ : ℝ) : weightedEndNormSq δ (fun _ => (0 : ℝ)) = 0 := by
  have hz : radialTermSq δ (fun _ => (0 : ℝ)) = 0 := by
    unfold radialTermSq; simp
  have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ : ℝ => (0 : ℝ) := by funext x; simp
  simp only [weightedEndNormSq, hd, hz, add_zero]

/-! ## The synthesised field weighted end norm (radial⊗angular Parseval) -/

/-- The **per-frequency mode end norm** of a 2-D field: the weighted radial end norm of the real part
plus that of the imaginary part of the `n`-th radial profile.  Nonnegative. -/
def fieldModeNormSq (δ : ℝ) (F : ℝ → angularL2) (n : ℤ) : ℝ :=
  weightedEndNormSq δ (fun σ => (fieldRadialProfile F n σ).re)
    + weightedEndNormSq δ (fun σ => (fieldRadialProfile F n σ).im)

theorem fieldModeNormSq_nonneg (δ : ℝ) (F : ℝ → angularL2) (n : ℤ) :
    0 ≤ fieldModeNormSq δ F n :=
  add_nonneg (weightedEndNormSq_nonneg _ _) (weightedEndNormSq_nonneg _ _)

/-- The **synthesised weighted `W^{2,2}_δ(Σ)` end norm² of a 2-D field**: the radial⊗angular Parseval
sum over frequency of the per-frequency mode end norms.  A `tsum` of nonnegative terms (so `0` when
the field has infinite end norm, and a genuine bound below the sum only under summability). -/
def fieldWeightedEndNormSq (δ : ℝ) (F : ℝ → angularL2) : ℝ := ∑' n : ℤ, fieldModeNormSq δ F n

theorem fieldWeightedEndNormSq_nonneg (δ : ℝ) (F : ℝ → angularL2) :
    0 ≤ fieldWeightedEndNormSq δ F :=
  tsum_nonneg fun n => fieldModeNormSq_nonneg δ F n

/-- **Per-slice radial⊗angular Parseval (the genuine analytic anchor of the synthesis).**  At each
longitudinal `σ` the angular `L²` energy of the field slice is the sum over frequency of the squared
moduli of its radial profiles — the order-0 term of the synthesised end norm is the genuine
angular-integrated radial `L²` energy.  Direct from the landed angular Parseval. -/
theorem field_angular_parseval_slice (F : ℝ → angularL2) (σ : ℝ) :
    ∑' n : ℤ, ‖fieldRadialProfile F n σ‖ ^ 2
      = ∫ θ : AddCircle catAngularPeriod, ‖(F σ) θ‖ ^ 2 ∂haarAddCircle := by
  simpa only [fieldRadialProfile] using catenoid_angular_parseval (F σ)

/-- A single mode `n ≠ n₀` (or its imaginary part) contributes the zero radial profile. -/
theorem fieldModeNormSq_separatedModeField_ne {n₀ n : ℤ} (R : ℝ → ℝ) (hne : n ≠ n₀) (δ : ℝ) :
    fieldModeNormSq δ (separatedModeField n₀ R) n = 0 := by
  have hprof : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n σ = 0 := by
    intro σ; rw [fieldRadialProfile_separatedModeField]; simp [hne]
  have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).re) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n σ).im) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  unfold fieldModeNormSq
  rw [hre, him, weightedEndNormSq_zero, add_zero]

/-- The own-frequency mode norm of a real single mode is exactly the radial end norm of its profile. -/
theorem fieldModeNormSq_separatedModeField_self (n₀ : ℤ) (R : ℝ → ℝ) (δ : ℝ) :
    fieldModeNormSq δ (separatedModeField n₀ R) n₀ = weightedEndNormSq δ R := by
  have hprof : ∀ σ, fieldRadialProfile (separatedModeField n₀ R) n₀ σ = (R σ : ℂ) := by
    intro σ; rw [fieldRadialProfile_separatedModeField]; simp
  have hre : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n₀ σ).re) = R := by
    funext σ; rw [hprof σ]; simp
  have him : (fun σ => (fieldRadialProfile (separatedModeField n₀ R) n₀ σ).im) = fun _ => (0 : ℝ) := by
    funext σ; rw [hprof σ]; simp
  unfold fieldModeNormSq
  rw [hre, him, weightedEndNormSq_zero, add_zero]

/-- **Consistency of the synthesis with the radial theory (non-degenerate witness).**  On a genuine
single separated mode `σ ↦ R(σ)·(angular character n₀)` with a real radial profile `R`, the
synthesised field weighted end norm is exactly the radial weighted end norm `weightedEndNormSq δ R`.
So the field norm restricts to the radial end norm on honest modes — the synthesis is not a vacuous
relabelling. -/
theorem fieldWeightedEndNormSq_separatedModeField (n₀ : ℤ) (R : ℝ → ℝ) (δ : ℝ) :
    fieldWeightedEndNormSq δ (separatedModeField n₀ R) = weightedEndNormSq δ R := by
  unfold fieldWeightedEndNormSq
  rw [tsum_eq_single n₀ (fun n hne => fieldModeNormSq_separatedModeField_ne R hne δ)]
  exact fieldModeNormSq_separatedModeField_self n₀ R δ

/-! ## Single-mode norms are dominated by the summed field norm -/

/-- Under summability (finite field end norm), each per-frequency mode norm is `≤` the full field
norm — the nonnegative family lies below its own sum. -/
theorem fieldModeNormSq_le_fieldWeightedEndNormSq {δ : ℝ} {F : ℝ → angularL2}
    (hsum : Summable (fun n : ℤ => fieldModeNormSq δ F n)) (n : ℤ) :
    fieldModeNormSq δ F n ≤ fieldWeightedEndNormSq δ F :=
  hsum.le_tsum n fun j _ => fieldModeNormSq_nonneg δ F j

/-! ## The three growing-coefficient functionals of an arbitrary field -/

/-- The `log r` slope functional (`b₀`) of a field: the `σ = 0` slope of the real part of its
`n = 0` radial profile. -/
def growB0 (F : ℝ → angularL2) : ℝ := deriv (fun σ => (fieldRadialProfile F 0 σ).re) 0

/-- The growing `r cos θ` amplitude functional (`a₁`) of a field: the growing part
`(R(0) + R'(0))/2` of the real part of its `n = 1` radial profile. -/
def growA1 (F : ℝ → angularL2) : ℝ :=
  ((fieldRadialProfile F 1 0).re + deriv (fun σ => (fieldRadialProfile F 1 σ).re) 0) / 2

/-- The growing `r sin θ` amplitude functional (`ã₁`) of a field: the growing part of the imaginary
part of its `n = 1` radial profile. -/
def growAt1 (F : ℝ → angularL2) : ℝ :=
  ((fieldRadialProfile F 1 0).im + deriv (fun σ => (fieldRadialProfile F 1 σ).im) 0) / 2

/-- The real part of the `n = 0` profile of a separated-harmonic field solves the `n = 0` radial ODE. -/
theorem solves0_reProfile {F : ℝ → angularL2} (hF : IsSeparatedHarmonic F) :
    Solves 0 (fun σ => (fieldRadialProfile F 0 σ).re) := by
  have h := (hF 0).1
  rw [mem_catRadialSolutions] at h
  simpa using h

/-- The real part of the `n = 1` profile of a separated-harmonic field solves the `n = 1` radial ODE. -/
theorem solves1_reProfile {F : ℝ → angularL2} (hF : IsSeparatedHarmonic F) :
    Solves 1 (fun σ => (fieldRadialProfile F 1 σ).re) := by
  have h := (hF 1).1
  rw [mem_catRadialSolutions] at h
  simpa using h

/-- The imaginary part of the `n = 1` profile of a separated-harmonic field solves the `n = 1` radial
ODE. -/
theorem solves1_imProfile {F : ℝ → angularL2} (hF : IsSeparatedHarmonic F) :
    Solves 1 (fun σ => (fieldRadialProfile F 1 σ).im) := by
  have h := (hF 1).2
  rw [mem_catRadialSolutions] at h
  simpa using h

/-! ## Full-space continuity of the three growing functionals against the synthesised norm -/

/-- **`b₀` continuity, full space.**  For a separated-harmonic field of finite weighted end norm the
`log r` slope functional is bounded by the synthesised field end norm with the coefficient-independent
constant `-(2δ+2)`. -/
theorem extraction_growB0_bound {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F)
    (hsum : Summable (fun n : ℤ => fieldModeNormSq δ F n)) :
    growB0 F ^ 2 ≤ (-(2 * δ + 2)) * fieldWeightedEndNormSq δ F := by
  have hadm0 : 2 * δ + 2 < 0 := by linarith
  set R := (fun σ => (fieldRadialProfile F 0 σ).re) with hR
  have hslope := radial_slope_bound_zero hadm0 (solves0_reProfile hF)
  -- W0 = weightedEndNormSq δ R ≤ fieldModeNormSq 0 ≤ fieldNorm
  have hW0mode : weightedEndNormSq δ R ≤ fieldModeNormSq δ F 0 := by
    unfold fieldModeNormSq
    have := weightedEndNormSq_nonneg δ (fun σ => (fieldRadialProfile F 0 σ).im)
    linarith
  have hW0 : weightedEndNormSq δ R ≤ fieldWeightedEndNormSq δ F :=
    le_trans hW0mode (fieldModeNormSq_le_fieldWeightedEndNormSq hsum 0)
  have hsl : (0 : ℝ) < -(2 * δ + 2) := by linarith
  have hstep : (-(2 * δ + 2)) * weightedEndNormSq δ R
      ≤ (-(2 * δ + 2)) * fieldWeightedEndNormSq δ F :=
    mul_le_mul_of_nonneg_left hW0 hsl.le
  -- growB0 F = deriv R 0
  show (deriv R 0) ^ 2 ≤ (-(2 * δ + 2)) * fieldWeightedEndNormSq δ F
  linarith [hslope, hstep]

/-- Domination of the `n = 1` growing amplitude by the synthesised norm, shared by the `cos`/`sin`
constituents.  For a `Solves 1` profile `R` with `weightedEndNormSq δ R ≤ fieldWeightedEndNormSq δ F`,
`((R 0 + R'(0))/2)² ≤ jetConst 1 δ · fieldWeightedEndNormSq δ F`. -/
theorem grow1_bound_of_solves {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2} {R : ℝ → ℝ}
    (hR : Solves 1 R) (hW : weightedEndNormSq δ R ≤ fieldWeightedEndNormSq δ F) :
    ((R 0 + deriv R 0) / 2) ^ 2 ≤ jetConst 1 δ * fieldWeightedEndNormSq δ F := by
  have hadm1 : 2 * (1 : ℝ) + 2 * δ + 2 < 0 := by linarith
  obtain ⟨hv, hd⟩ := radial_jet_bound_pos (by norm_num) hadm1 hR
  have hjc : 0 < jetConst 1 δ := jetConst_pos (by norm_num) hadm1
  have hfnn : 0 ≤ fieldWeightedEndNormSq δ F := fieldWeightedEndNormSq_nonneg δ F
  have hstep : jetConst 1 δ * weightedEndNormSq δ R
      ≤ jetConst 1 δ * fieldWeightedEndNormSq δ F := mul_le_mul_of_nonneg_left hW hjc.le
  nlinarith [hv, hd, sq_nonneg (R 0 - deriv R 0), hstep]

/-- **`a₁` continuity, full space.**  The growing `r cos θ` amplitude functional is bounded by the
synthesised field end norm with the coefficient-independent constant `jetConst 1 δ`. -/
theorem extraction_growA1_bound {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F)
    (hsum : Summable (fun n : ℤ => fieldModeNormSq δ F n)) :
    growA1 F ^ 2 ≤ jetConst 1 δ * fieldWeightedEndNormSq δ F := by
  set R := (fun σ => (fieldRadialProfile F 1 σ).re) with hR
  have hWmode : weightedEndNormSq δ R ≤ fieldModeNormSq δ F 1 := by
    unfold fieldModeNormSq
    have := weightedEndNormSq_nonneg δ (fun σ => (fieldRadialProfile F 1 σ).im)
    linarith
  have hW : weightedEndNormSq δ R ≤ fieldWeightedEndNormSq δ F :=
    le_trans hWmode (fieldModeNormSq_le_fieldWeightedEndNormSq hsum 1)
  exact grow1_bound_of_solves hδ2 (solves1_reProfile hF) hW

/-- **`ã₁` continuity, full space.**  The growing `r sin θ` amplitude functional is bounded by the
synthesised field end norm with the coefficient-independent constant `jetConst 1 δ`. -/
theorem extraction_growAt1_bound {δ : ℝ} (hδ2 : δ < -2) {F : ℝ → angularL2}
    (hF : IsSeparatedHarmonic F)
    (hsum : Summable (fun n : ℤ => fieldModeNormSq δ F n)) :
    growAt1 F ^ 2 ≤ jetConst 1 δ * fieldWeightedEndNormSq δ F := by
  set R := (fun σ => (fieldRadialProfile F 1 σ).im) with hR
  have hWmode : weightedEndNormSq δ R ≤ fieldModeNormSq δ F 1 := by
    unfold fieldModeNormSq
    have := weightedEndNormSq_nonneg δ (fun σ => (fieldRadialProfile F 1 σ).re)
    linarith
  have hW : weightedEndNormSq δ R ≤ fieldWeightedEndNormSq δ F :=
    le_trans hWmode (fieldModeNormSq_le_fieldWeightedEndNormSq hsum 1)
  exact grow1_bound_of_solves hδ2 (solves1_imProfile hF) hW

/-- **`paper1_harmonic_field_W22_synthesis_from_separated_modes` (rows 5–8 shared synthesis; field 5
full-space extraction continuity).**  The three parts:

1. **Radial⊗angular Parseval, per slice** — at each `σ` the angular `L²` energy of the field slice is
   the sum over frequency of the squared moduli of its radial profiles (`field_angular_parseval_slice`);
2. **Synthesis consistency** — on a genuine single separated mode with a real radial profile `R` the
   synthesised field end norm `fieldWeightedEndNormSq` is exactly the radial end norm
   `weightedEndNormSq δ R` (non-degenerate witness);
3. **Full-space extraction continuity** — there is a coefficient-independent `K > 0` such that for
   *every* separated-harmonic field `F` of finite weighted end norm, all three growing-coefficient
   functionals `growB0, growA1, growAt1` are dominated by `K · fieldWeightedEndNormSq δ F`.  This is the
   promised composition of the synthesis with the extraction, upgrading field 5's continuity from the
   finite head field to the full separated-harmonic space.

LIMITATION: `fieldWeightedEndNormSq` is the radial⊗angular Parseval synthesis of `W^{2,2}_δ(Σ)`; its
order-0 term is the genuine angular-integrated radial `L²` energy (part 1), its order-1/2 terms inherit
the Lockhart–McOwen cylindrical reduction of `weightedEndNormSq`.  Only `δ < -2` of the window
`δ ∈ (-3,-2)` is load-bearing; `-3 < δ` excludes `n = 2`.  Rows 5–8 stay `reduction`. -/
theorem paper1_harmonic_field_W22_synthesis_from_separated_modes {δ : ℝ}
    (_hδ1 : -3 < δ) (hδ2 : δ < -2) :
    (∀ (F : ℝ → angularL2) (σ : ℝ),
        ∑' n : ℤ, ‖fieldRadialProfile F n σ‖ ^ 2
          = ∫ θ : AddCircle catAngularPeriod, ‖(F σ) θ‖ ^ 2 ∂haarAddCircle) ∧
      (∀ (n₀ : ℤ) (R : ℝ → ℝ),
        fieldWeightedEndNormSq δ (separatedModeField n₀ R) = weightedEndNormSq δ R) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ F : ℝ → angularL2, IsSeparatedHarmonic F →
        Summable (fun n : ℤ => fieldModeNormSq δ F n) →
          growB0 F ^ 2 ≤ K * fieldWeightedEndNormSq δ F ∧
            growA1 F ^ 2 ≤ K * fieldWeightedEndNormSq δ F ∧
            growAt1 F ^ 2 ≤ K * fieldWeightedEndNormSq δ F := by
  refine ⟨fun F σ => field_angular_parseval_slice F σ,
    fun n₀ R => fieldWeightedEndNormSq_separatedModeField n₀ R δ, ?_⟩
  refine ⟨max (jetConst 1 δ) (-(2 * δ + 2)), ?_, ?_⟩
  · have hadm1 : 2 * (1 : ℝ) + 2 * δ + 2 < 0 := by linarith
    exact lt_max_of_lt_left (jetConst_pos (by norm_num) hadm1)
  · intro F hF hsum
    have hfnn : 0 ≤ fieldWeightedEndNormSq δ F := fieldWeightedEndNormSq_nonneg δ F
    have hKjc : jetConst 1 δ ≤ max (jetConst 1 δ) (-(2 * δ + 2)) := le_max_left _ _
    have hKsl : -(2 * δ + 2) ≤ max (jetConst 1 δ) (-(2 * δ + 2)) := le_max_right _ _
    refine ⟨?_, ?_, ?_⟩
    · have hb := extraction_growB0_bound hδ2 hF hsum
      nlinarith [hb, mul_le_mul_of_nonneg_right hKsl hfnn]
    · have ha := extraction_growA1_bound hδ2 hF hsum
      nlinarith [ha, mul_le_mul_of_nonneg_right hKjc hfnn]
    · have ha := extraction_growAt1_bound hδ2 hF hsum
      nlinarith [ha, mul_le_mul_of_nonneg_right hKjc hfnn]

end SteklovLean.CatenoidW22FieldSynthesis

end

section AxiomCheck

open SteklovLean.CatenoidW22FieldSynthesis

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.weightedEndNormSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.weightedEndNormSq_zero

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_nonneg

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq_nonneg

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.field_angular_parseval_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.field_angular_parseval_slice

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_separatedModeField_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_separatedModeField_ne

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_separatedModeField_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_separatedModeField_self

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq_separatedModeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldWeightedEndNormSq_separatedModeField

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_le_fieldWeightedEndNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.fieldModeNormSq_le_fieldWeightedEndNormSq

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.growB0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.growB0

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.growA1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.growA1

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.growAt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.growAt1

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.solves0_reProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.solves0_reProfile

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.solves1_reProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.solves1_reProfile

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.solves1_imProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.solves1_imProfile

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.extraction_growB0_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.extraction_growB0_bound

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.grow1_bound_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.grow1_bound_of_solves

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.extraction_growA1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.extraction_growA1_bound

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.extraction_growAt1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.extraction_growAt1_bound

/-- info: 'SteklovLean.CatenoidW22FieldSynthesis.paper1_harmonic_field_W22_synthesis_from_separated_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidW22FieldSynthesis.paper1_harmonic_field_W22_synthesis_from_separated_modes

end AxiomCheck
