module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Paper1Input
public import SteklovLean.IntrinsicBoundarySobolevHsFractional
public import SteklovLean.BoundaryRellichEmbedding
public import SteklovLean.BoundarySobolevInclusion

@[expose] public section

/-!
# The boundary Sobolev embeddings as the intrinsic geometric boundary energy

This module isolates the three boundary-embedding fields of `Paper1AnalyticInput` — `emb`
(field 21, `H¹(∂Σ) ↪ L²(∂Σ)`), `i32` (field 24, `H^{3/2} ↪ H¹`) and `i12` (field 25,
`H^{1/2} ↪ L²`) — into a dependent-field slice `Paper1BoundaryEmbeddingFields`, in the exact
style of `Paper1InvariantLaplacianCarrier`, and **re-plumbs the compiled interface fields onto the
landed intrinsic geometric boundary energy** rather than onto the coefficient model.

The concrete carrier is the genuine real boundary `L²` scale
`ActualBoundarySobolevScale` on `∂Σ = ⊔_κ S¹`: the target `H = BoundaryL2 κ = ⊕_κ L²(S¹)` is the
actual real `L²` space (`H⁰(∂Σ) = L²(∂Σ)` holds by construction, not as a premise), and the
positive-order source carriers are the conjugate-symmetric Fourier scales.

The payoff theorems consume the intrinsic energy identities already proved on this carrier:

* `intrinsicBoundaryEmbeddingFields_emb_norm_sq_eq_dirichlet` (**field 21**) — the installed
  interface `emb` field has source-norm equal to the intrinsic **first-order Dirichlet energy**
  `‖emb f‖²_{L²(∂Σ)} + ‖Du‖²_{L²(∂Σ)}` of the actual real boundary field `emb f` and its angular
  derivative `Du = boundaryAngularDeriv f`, a genuine real `L²(∂Σ)` field whose Fourier
  coefficients are `i·n` times those of `emb f`
  (`intrinsicBoundaryEmbeddingFields_emb_deriv_relation`).  At integer order the weight
  `1 + n²` splits into two genuine `L²` energies, so this is the true geometric Dirichlet energy on
  the round-circle boundary, an exact isometry with no collar constant and no carrier-equality
  premise.  This is the concrete re-plumbing that grounds field 21.

* `intrinsicBoundaryEmbeddingFields_i12_norm_sq_eq_boundary_fourier_energy` (**field 25**) and
  `intrinsicBoundaryEmbeddingFields_i32_norm_sq_eq_boundary_fourier_energy` (**field 24**) — the
  installed interface `i12`/`i32` fields have source-norm equal to the `⟨n⟩^{2s}`-weighted
  **spectral Fourier energy** of the actual real boundary field they synthesize.

## What this does and does not establish

`emb` (field 21) grounds fully: at integer order the intrinsic first-order **Dirichlet energy** is
the genuine geometric `H¹` boundary Sobolev energy (derivatives, not spectral weights), realised on
actual `L²(∂Σ)` fields with no premise, so the compiled interface field is literally the intrinsic
geometric embedding.

`i12`/`i32` (fields 24, 25) re-plumb only onto the **spectral** `⟨n⟩^{2s}`-weighted Fourier energy.
At half-integer order the weight `(1+n²)^s` is irreducibly fractional (not a finite sum of `n^{2k}`),
so it is not a Dirichlet-type energy of integer derivatives; identifying the spectral norm with the
intrinsic Gagliardo/Aronszajn double-integral `H^s` seminorm has no Mathlib support on `AddCircle`
(there is no `H^s` Gagliardo seminorm), and is a genuine dead-end, not a skipped lemma.  Hence these
two rows stay `reduction`: the re-plumbing reaches the spectral geometric energy but not the
fractional Gagliardo seminorm.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.Paper1BoundaryEmbeddingCarrier

open SteklovLean.Paper1Input

/-- The exact dependent type of the three boundary-embedding fields (21, 24, 25) of
`Paper1AnalyticInput`, isolated from all unrelated analytic inputs. -/
structure Paper1BoundaryEmbeddingFields
    (B32 B12 V H : Type*)
    [NormedAddCommGroup B32] [NormedSpace ℝ B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  emb : V →L[ℝ] H
  i32 : B32 →L[ℝ] V
  i12 : B12 →L[ℝ] H

section FullInputProjection

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]

/-- Forgetting all unrelated fields of a full Paper 1 package gives the boundary-embedding
fragment literally, without a transport or equality premise. -/
def paper1AnalyticInputBoundaryEmbeddingFields
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    Paper1BoundaryEmbeddingFields B32 B12 V H where
  emb := P.emb
  i32 := P.i32
  i12 := P.i12

@[simp] theorem paper1AnalyticInputBoundaryEmbeddingFields_emb
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    (paper1AnalyticInputBoundaryEmbeddingFields P).emb = P.emb := rfl

@[simp] theorem paper1AnalyticInputBoundaryEmbeddingFields_i32
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    (paper1AnalyticInputBoundaryEmbeddingFields P).i32 = P.i32 := rfl

@[simp] theorem paper1AnalyticInputBoundaryEmbeddingFields_i12
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    (paper1AnalyticInputBoundaryEmbeddingFields P).i12 = P.i12 := rfl

end FullInputProjection

section IntrinsicCarrier

open SteklovLean.CircleFourierL2
open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.BoundaryCircle.IntrinsicH1
open SteklovLean.BoundaryCircle.IntrinsicHsFractional

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- The three boundary embeddings on the genuine real boundary `L²` scale `∂Σ = ⊔_κ S¹`.  The
target is the actual real `L²(∂Σ)` and the maps are exactly the installed interface fields
`ActualBoundarySobolevScale.emb/i32/i12`. -/
noncomputable def intrinsicBoundaryEmbeddingFields (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ] :
    Paper1BoundaryEmbeddingFields (B32 κ) (B12 κ) (V1 κ) (BoundaryL2 κ) where
  emb := emb
  i32 := i32
  i12 := i12

@[simp] theorem intrinsicBoundaryEmbeddingFields_emb_eq :
    (intrinsicBoundaryEmbeddingFields κ).emb = emb := rfl

@[simp] theorem intrinsicBoundaryEmbeddingFields_i32_eq :
    (intrinsicBoundaryEmbeddingFields κ).i32 = i32 := rfl

@[simp] theorem intrinsicBoundaryEmbeddingFields_i12_eq :
    (intrinsicBoundaryEmbeddingFields κ).i12 = i12 := rfl

/-! ### Coefficient readings of the synthesized boundary fields -/

/-- The genuine Fourier coefficient of the actual real boundary field `emb f` is the carrier
coefficient. -/
theorem fourierCoeff_emb (f : V1 κ) (k : κ) (n : ℤ) :
    fourierCoeff (complexify ((emb f) k)) n = f.1 (k, n) := by
  rw [show fourierCoeff (complexify ((emb f) k)) n = boundaryFourierLp (emb f) (k, n) from by
        rw [boundaryFourierLp_apply, circleFourierEquiv_apply],
    emb_apply_synthesis, boundaryFourierLp_boundaryRealSynthesize, finiteHsZeroEquivLp_apply,
    conjugateSymmetricFiniteHsInclusion_apply_coeff]

/-- The genuine Fourier coefficient of the actual real boundary field `i12 f` is the carrier
coefficient. -/
theorem fourierCoeff_i12 (f : B12 κ) (k : κ) (n : ℤ) :
    fourierCoeff (complexify ((i12 f) k)) n = f.1 (k, n) := by
  rw [show fourierCoeff (complexify ((i12 f) k)) n = boundaryFourierLp (i12 f) (k, n) from by
        rw [boundaryFourierLp_apply, circleFourierEquiv_apply],
    i12_apply_synthesis, boundaryFourierLp_boundaryRealSynthesize, finiteHsZeroEquivLp_apply,
    conjugateSymmetricFiniteHsHalfToZero_apply_coeff]

/-- The genuine Fourier coefficient of the actual real boundary field `emb (i32 f)` is the carrier
coefficient of `f` (both `i32` and `emb` preserve coefficients). -/
theorem fourierCoeff_emb_i32 (f : B32 κ) (k : κ) (n : ℤ) :
    fourierCoeff (complexify ((emb (i32 f)) k)) n = f.1 (k, n) := by
  rw [fourierCoeff_emb, i32_apply_coeff]

/-! ### Field 21 (`emb`): the intrinsic first-order Dirichlet energy -/

/-- **Field 21 re-plumbed onto the intrinsic Dirichlet energy.**  The installed interface `emb`
field has source-norm equal to the first-order **Dirichlet energy** of the actual real boundary
field `emb f` and its intrinsic angular derivative `boundaryAngularDeriv f`, both genuine
`L²(∂Σ)` fields.  This is the exact intrinsic geometric `H¹` boundary energy (integer order, so the
weight `1 + n²` is a genuine sum of `L²` energies), with no Fourier-model carrier and no
carrier-equality premise. -/
theorem intrinsicBoundaryEmbeddingFields_emb_norm_sq_eq_dirichlet (f : V1 κ) :
    ‖f‖ ^ 2 =
      ‖(intrinsicBoundaryEmbeddingFields κ).emb f‖ ^ 2 +
        ‖boundaryAngularDeriv f‖ ^ 2 :=
  carrier_norm_sq_eq_dirichlet f

/-- The intrinsic angular derivative `boundaryAngularDeriv f` is the angular derivative of the
installed `emb f`: its Fourier coefficients are `i·n` times those of `emb f` — exactly the relation
a `C¹` boundary field satisfies by periodic integration by parts. -/
theorem intrinsicBoundaryEmbeddingFields_emb_deriv_relation (f : V1 κ) (k : κ) (n : ℤ) :
    fourierCoeff (complexify ((boundaryAngularDeriv f) k)) n =
      Complex.I * (n : ℂ) *
        fourierCoeff (complexify (((intrinsicBoundaryEmbeddingFields κ).emb f) k)) n :=
  boundaryAngularDeriv_deriv_relation f k n

/-! ### Field 22 (`emb_compact`) and field 23 (`emb_inj`): the same installed `emb` map

The installed interface `emb` field re-plumbed above onto the intrinsic first-order Dirichlet
energy is *literally* `ActualBoundarySobolevScale.emb = paper1EmbField (fourierEquivalences κ)`, the
map whose compactness (`isCompactOperator_emb`) and injectivity (`paper1EmbField_injective`) are
already proved on the genuine real boundary carrier `BoundaryL2 κ = ⊕_κ L²(S¹)`.  Because
`intrinsicBoundaryEmbeddingFields_emb_eq` is definitional (`rfl`), those two properties transfer to
the carrier field with no further hypothesis: the very same intrinsic `H¹`-energy identification
that grounds field 21 grounds fields 22 and 23. -/

/-- **Field 22 (`emb_compact`) on the intrinsic energy carrier.**  The installed interface `emb`
field — the exact map whose source-norm is the intrinsic first-order Dirichlet energy
(`intrinsicBoundaryEmbeddingFields_emb_norm_sq_eq_dirichlet`) — is a **compact operator**
`H¹(∂Σ) ↪ L²(∂Σ)` on the genuine real boundary carrier `BoundaryL2 κ = ⊕_κ L²(S¹)`, with no
`H¹`/`L²` identification assumed beyond the constructed real Fourier realisation of `∂Σ` as a finite
union of round circles.  This is `ActualBoundarySobolevScale.isCompactOperator_emb` read through the
carrier field (`intrinsicBoundaryEmbeddingFields_emb_eq`, definitional). -/
theorem intrinsicBoundaryEmbeddingFields_emb_isCompactOperator :
    IsCompactOperator
      (((intrinsicBoundaryEmbeddingFields κ).emb : V1 κ →L[ℝ] BoundaryL2 κ) :
        V1 κ → BoundaryL2 κ) :=
  isCompactOperator_emb

/-- **Field 23 (`emb_inj`) on the intrinsic energy carrier.**  The installed interface `emb` field
is **injective**: it is `paper1EmbField (fourierEquivalences κ)`, whose injectivity is derived from
the pointwise Fourier-coefficient identity via `Lp.ext` on the genuine real carrier
(`conjugateSymmetricFiniteHsInclusion_injective`), with no injectivity field or hypothesis consumed.
This is `paper1EmbField_injective (fourierEquivalences κ)` read through the carrier field
(`intrinsicBoundaryEmbeddingFields_emb_eq`, definitional). -/
theorem intrinsicBoundaryEmbeddingFields_emb_injective :
    Function.Injective (intrinsicBoundaryEmbeddingFields κ).emb :=
  paper1EmbField_injective (fourierEquivalences κ)

/-! ### Fields 24/25 (`i32`, `i12`): the spectral fractional Fourier energy -/

/-- **Field 25 re-plumbed onto the spectral `H^{1/2}` energy.**  The installed interface `i12`
field has source-norm equal to the `⟨n⟩ = (1+n²)^{1/2}`-weighted Fourier energy of the actual real
boundary field `i12 f`.  This is the spectral geometric energy, not the fractional Gagliardo
seminorm (see the module docstring), so field 25 stays `reduction`. -/
theorem intrinsicBoundaryEmbeddingFields_i12_norm_sq_eq_boundary_fourier_energy (f : B12 κ) :
    ‖f‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖fourierCoeff (complexify (((intrinsicBoundaryEmbeddingFields κ).i12 f) p.1)) p.2‖ ^ 2 := by
  rw [carrier_norm_sq_eq_boundary_fourier_energy (show (0 : ℝ) ≤ 1 / 2 by norm_num) f]
  exact tsum_congr fun p => by
    rw [fourierCoeff_realField, intrinsicBoundaryEmbeddingFields_i12_eq, fourierCoeff_i12]

/-- **Field 24 re-plumbed onto the spectral `H^{3/2}` energy.**  The installed interface `i32`
field composes with `emb` to the actual real boundary field `emb (i32 f)`, whose
`⟨n⟩³ = (1+n²)^{3/2}`-weighted Fourier energy equals the `B32` source-norm.  Spectral, not
Gagliardo (see the module docstring), so field 24 stays `reduction`. -/
theorem intrinsicBoundaryEmbeddingFields_i32_norm_sq_eq_boundary_fourier_energy (f : B32 κ) :
    ‖f‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) *
        ‖fourierCoeff (complexify
          ((emb ((intrinsicBoundaryEmbeddingFields κ).i32 f)) p.1)) p.2‖ ^ 2 := by
  rw [carrier_norm_sq_eq_boundary_fourier_energy (show (0 : ℝ) ≤ 3 / 2 by norm_num) f]
  exact tsum_congr fun p => by
    rw [fourierCoeff_realField, intrinsicBoundaryEmbeddingFields_i32_eq, fourierCoeff_emb_i32]

end IntrinsicCarrier

end SteklovLean.Paper1BoundaryEmbeddingCarrier

section AxiomCheck

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.paper1AnalyticInputBoundaryEmbeddingFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.paper1AnalyticInputBoundaryEmbeddingFields

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_norm_sq_eq_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_norm_sq_eq_dirichlet

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_deriv_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_deriv_relation

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_isCompactOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_isCompactOperator

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_emb_injective

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_i12_norm_sq_eq_boundary_fourier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_i12_norm_sq_eq_boundary_fourier_energy

/-- info: 'SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_i32_norm_sq_eq_boundary_fourier_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1BoundaryEmbeddingCarrier.intrinsicBoundaryEmbeddingFields_i32_norm_sq_eq_boundary_fourier_energy

end AxiomCheck
