module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.BoundaryRellichEmbedding
public import SteklovLean.CylinderFourierODE

@[expose] public section

/-!
# The intrinsic first-order (H¹) Sobolev norm of the geometric boundary

The boundary reduction installs the positive Sobolev source carrier as the weighted Fourier
coefficient model `V = ConjugateSymmetricFiniteHs κ 1`, whose norm is the `⟨n⟩ = (1+n²)^{1/2}`
weighted `ℓ²` sum of coefficients (`norm_sq_finiteHs_eq_tsum` at `s = 1`).  Rows 21–26 of the
alignment ledger all name, as their single open obligation, *an intrinsic geometric boundary
Sobolev/Fourier equivalence identifying this positive-order carrier with the intrinsic `H¹` of the
curved boundary*.

This module supplies the `H¹`-order half of that identification, **without assuming the Fourier
model**.  The intrinsic first-order energy of an actual real `L²` field `u` on the boundary is its
Dirichlet energy
`‖u‖²_{L²(∂Σ)} + ‖Du‖²_{L²(∂Σ)}`,
where `Du` is the angular derivative — the derivative characterised intrinsically by the periodic
integration-by-parts identity `fourierCoeff (Du) n = i·n · fourierCoeff u n` that every genuine
`C¹` boundary field satisfies (`CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq`).  The main
results are:

* `circle_dirichlet_norm_sq_eq_weighted_tsum` — on one round circle, the Dirichlet energy of a field
  whose derivative satisfies the intrinsic coefficient identity equals the `⟨n⟩²`-weighted `ℓ²` sum
  `∑ (1+n²)|c_n|²`.  An **exact** identity (constant `1`), because the boundary component carries the
  standard round metric.
* `intrinsic_deriv_coeff_relation` — the coefficient identity used as a hypothesis above is exactly
  the conclusion of the periodic integration-by-parts theorem, so the hypothesis is realised by
  every genuine `C¹` periodic representative (it is not a Fourier-model assumption).
* `boundary_dirichlet_norm_sq_eq_weighted_tsum` — the same identity assembled over the finite family
  of boundary circles `∂Σ = ⊔_κ S¹`, matching the flat coefficient vector `boundaryFourierLp`.

## What this does and does not establish

The boundary carrier in this development is `BoundaryL2 κ = ⊕_κ L²(S¹)`, the finite disjoint union of
**round** circles; the curved geometry of `Σ` is carried by the interior collar (with its two-sided
metric bounds), not by a separate boundary metric.  Consequently the intrinsic-to-Fourier
identification at the boundary is an *exact* isometry rather than a merely two-sided equivalence, and
no collar metric constant enters.  This closes the `H¹`-order identification the row-21/22 reports
flagged as missing; it does **not** address the `H^{1/2}`/`H^{3/2}` orders (rows 24, 25) nor prove
that `Du` is the *weak* derivative of `u` for a general (non-`C¹`) `H¹` field — for smooth
representatives it is the genuine derivative, which is what pins the coefficient identity.
-/

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal Interval

noncomputable section

namespace SteklovLean.BoundaryCircle.IntrinsicH1

open SteklovLean.CircleFourierL2
open SteklovLean.BoundaryRealL2

/-! ## 1. Single round circle: Dirichlet energy is the `⟨n⟩²`-weighted coefficient sum -/

/-- Parseval on one round circle: the `L²` norm-square is the coefficient `ℓ²` sum. -/
theorem norm_sq_eq_tsum_fourierCoeff (G : ComplexCircleL2) :
    ‖G‖ ^ 2 = ∑' n : ℤ, ‖fourierCoeff G n‖ ^ 2 := by
  have h2 : ‖circleFourierEquiv G‖ ^ 2 = ∑' n : ℤ, ‖circleFourierEquiv G n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num) (circleFourierEquiv G)
  rw [← circleFourierEquiv.norm_map G, h2]
  exact tsum_congr (fun n => by rw [circleFourierEquiv_apply])

/-- The pointwise consequence of the intrinsic derivative identity: the derivative coefficient
square is `n²` times the coefficient square. -/
private theorem norm_sq_deriv_coeff (F F' : ComplexCircleL2)
    (hderiv : ∀ n : ℤ, fourierCoeff F' n = Complex.I * (n : ℂ) * fourierCoeff F n) (n : ℤ) :
    ‖fourierCoeff F' n‖ ^ 2 = (n : ℝ) ^ 2 * ‖fourierCoeff F n‖ ^ 2 := by
  rw [hderiv n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]

/-- The `⟨n⟩²`-weighted coefficient family of a field with an intrinsic derivative is summable. -/
theorem summable_weighted_of_deriv (F F' : ComplexCircleL2)
    (hderiv : ∀ n : ℤ, fourierCoeff F' n = Complex.I * (n : ℂ) * fourierCoeff F n) :
    Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖fourierCoeff F n‖ ^ 2 := by
  have h0 : Summable fun n : ℤ => ‖fourierCoeff F n‖ ^ 2 := summable_sq_circle_fourierCoeff F
  have h1 : Summable fun n : ℤ => ‖fourierCoeff F' n‖ ^ 2 := summable_sq_circle_fourierCoeff F'
  have h2 : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖fourierCoeff F n‖ ^ 2 :=
    h1.congr (fun n => norm_sq_deriv_coeff F F' hderiv n)
  refine (h0.add h2).congr (fun n => ?_)
  ring

/-- **Intrinsic `H¹` identity on one round circle.**  If `F'` is the angular derivative of `F` in
the intrinsic sense that its Fourier coefficients are `i·n` times those of `F`, then the Dirichlet
energy `‖F‖² + ‖F'‖²` equals the `⟨n⟩²`-weighted coefficient sum `∑ (1+n²)|c_n|²`.

The hypothesis is precisely what the periodic integration-by-parts identity delivers for a genuine
`C¹` representative (`intrinsic_deriv_coeff_relation`); no Fourier-model equivalence is assumed. -/
theorem circle_dirichlet_norm_sq_eq_weighted_tsum (F F' : ComplexCircleL2)
    (hderiv : ∀ n : ℤ, fourierCoeff F' n = Complex.I * (n : ℂ) * fourierCoeff F n) :
    ‖F‖ ^ 2 + ‖F'‖ ^ 2 = ∑' n : ℤ, (1 + (n : ℝ) ^ 2) * ‖fourierCoeff F n‖ ^ 2 := by
  have h0 : Summable fun n : ℤ => ‖fourierCoeff F n‖ ^ 2 := summable_sq_circle_fourierCoeff F
  have h2 : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖fourierCoeff F n‖ ^ 2 :=
    (summable_sq_circle_fourierCoeff F').congr (fun n => norm_sq_deriv_coeff F F' hderiv n)
  rw [norm_sq_eq_tsum_fourierCoeff F, norm_sq_eq_tsum_fourierCoeff F',
    tsum_congr (fun n => norm_sq_deriv_coeff F F' hderiv n), ← Summable.tsum_add h0 h2]
  exact tsum_congr (fun n => by ring)

/-! ## 2. The intrinsic derivative coefficient identity is the genuine derivative relation -/

/-- The hypothesis of `circle_dirichlet_norm_sq_eq_weighted_tsum` is exactly the conclusion of the
periodic integration-by-parts identity: for a genuine `C¹` periodic representative `f` with
derivative `f₁` (both on the period `2π`), the `AddCircle` classes `F = liftIoc f`, `F' = liftIoc f₁`
satisfy `fourierCoeff F' n = i·n · fourierCoeff F n` for every mode `n`.

This shows the intrinsic derivative hypothesis is realised by actual differentiable boundary fields —
it is not a coefficient-model postulate. -/
theorem intrinsic_deriv_coeff_relation {f f1 : ℝ → ℂ}
    (hf : ∀ x, x ∈ [[(0 : ℝ), 2 * Real.pi]] → HasDerivAt f (f1 x) x)
    (hf1 : IntervalIntegrable f1 volume 0 (2 * Real.pi))
    (hper : f (2 * Real.pi) = f 0) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f1) n =
      Complex.I * (n : ℂ) * fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f) n :=
  SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq n hf hf1 hper

/-! ## 3. The finite family of boundary circles `∂Σ = ⊔_κ S¹` -/

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- Each boundary component's flat Fourier coefficient is the genuine circle Fourier coefficient of
the complexified real field on that component. -/
theorem norm_boundaryFourierLp_component (f : BoundaryL2 κ) (k : κ) (n : ℤ) :
    ‖boundaryFourierLp f (k, n)‖ = ‖fourierCoeff (complexify (f k)) n‖ := by
  rw [boundaryFourierLp_apply, circleFourierEquiv_apply]

/-- The `⟨n⟩²`-weighted coefficient family of the whole boundary field is summable. -/
theorem summable_boundary_weighted (f f' : BoundaryL2 κ)
    (hderiv : ∀ (k : κ) (n : ℤ),
      fourierCoeff (complexify (f' k)) n = Complex.I * (n : ℂ) * fourierCoeff (complexify (f k)) n) :
    Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) * ‖boundaryFourierLp f p‖ ^ 2 := by
  rw [summable_prod_of_nonneg (fun p => by positivity)]
  refine ⟨fun k => ?_, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  refine (summable_weighted_of_deriv (complexify (f k)) (complexify (f' k)) (hderiv k)).congr
    (fun n => ?_)
  rw [norm_boundaryFourierLp_component]

/-- **Intrinsic `H¹` identity on the boundary `∂Σ = ⊔_κ S¹`.**  For real `L²` boundary fields
`f, f'` with `f'` the componentwise angular derivative of `f` (intrinsic coefficient identity), the
total Dirichlet energy equals the `⟨n⟩²`-weighted sum of the flat boundary Fourier coefficients. -/
theorem boundary_dirichlet_norm_sq_eq_weighted_tsum (f f' : BoundaryL2 κ)
    (hderiv : ∀ (k : κ) (n : ℤ),
      fourierCoeff (complexify (f' k)) n = Complex.I * (n : ℂ) * fourierCoeff (complexify (f k)) n) :
    ‖f‖ ^ 2 + ‖f'‖ ^ 2 =
      ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) * ‖boundaryFourierLp f p‖ ^ 2 := by
  have hcomp : ∀ k : κ, ‖f k‖ ^ 2 + ‖f' k‖ ^ 2 =
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) * ‖boundaryFourierLp f (k, n)‖ ^ 2 := by
    intro k
    have hid := circle_dirichlet_norm_sq_eq_weighted_tsum
      (complexify (f k)) (complexify (f' k)) (hderiv k)
    rw [norm_complexify (f k), norm_complexify (f' k)] at hid
    rw [hid]
    exact tsum_congr (fun n => by rw [norm_boundaryFourierLp_component])
  have hjoint := summable_boundary_weighted f f' hderiv
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : κ => CircleL2) f,
    PiLp.norm_sq_eq_of_L2 (fun _ : κ => CircleL2) f',
    hjoint.tsum_prod, tsum_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => hcomp k)

/-! ## 4. Identification of the `H¹` carrier `V` with the intrinsic boundary Dirichlet energy

The positive-order boundary source carrier the reduction installs is
`V = ConjugateSymmetricFiniteHs κ 1`.  Here we show its norm is **exactly** the intrinsic
first-order Dirichlet energy of the actual real boundary `L²` field it synthesizes:
`‖f‖²_V = ‖emb f‖²_{L²(∂Σ)} + ‖Du‖²_{L²(∂Σ)}`,
where `emb f` is the genuine real boundary field and `Du = boundaryAngularDeriv f` is another genuine
real boundary field whose Fourier coefficients are `i·n` times those of `emb f` — the intrinsic
angular derivative relation (`boundaryAngularDeriv_deriv_relation`, matching
`intrinsic_deriv_coeff_relation`).  This exhibits `V` as the intrinsic `H¹` of `∂Σ`: its norm is a
physical Dirichlet energy, not merely a weighted coefficient model. -/

section Identification

open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable [Nonempty κ]

/-- The subtype norm on the conjugate-symmetric carrier is the ambient coefficient norm. -/
theorem norm_conjugateSymmetric_eq {s : ℝ} (y : ConjugateSymmetricFiniteHs κ s) :
    ‖y‖ = ‖y.1‖ := Submodule.coe_norm y

/-- Real Fourier synthesis is norm-preserving: it is the inverse of the boundary Fourier isometry. -/
theorem norm_boundaryRealSynthesize (y : ConjugateSymmetricFiniteHs κ 0) :
    ‖boundaryRealSynthesize y‖ = ‖y.1‖ := by
  rw [← boundaryFourierRealEquiv_symm_apply, (boundaryFourierRealEquiv (κ := κ)).symm.norm_map,
    norm_conjugateSymmetric_eq]

/-- The angular-derivative coefficient sequence of an `H¹` element: `c_p ↦ i·n·c_p`. -/
def derivCoeff (f : ConjugateSymmetricFiniteHs κ 1) (p : κ × ℤ) : ℂ :=
  Complex.I * (p.2 : ℂ) * f.1 p

theorem norm_sq_derivCoeff (f : ConjugateSymmetricFiniteHs κ 1) (p : κ × ℤ) :
    ‖derivCoeff f p‖ ^ 2 = (p.2 : ℝ) ^ 2 * ‖f.1 p‖ ^ 2 := by
  rw [derivCoeff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]

theorem memℓp_derivCoeff (f : ConjugateSymmetricFiniteHs κ 1) : Memℓp (derivCoeff f) 2 := by
  refine memℓp_gen ?_
  refine (summable_finiteHs_weight (s := (1 : ℝ)) f.1).of_nonneg_of_le
    (fun p => by positivity) (fun p => ?_)
  rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_sq_derivCoeff,
    Real.rpow_one]
  nlinarith [sq_nonneg (p.2 : ℝ), sq_nonneg ‖f.1 p‖,
    mul_nonneg (sq_nonneg (p.2 : ℝ)) (sq_nonneg ‖f.1 p‖)]

/-- The angular-derivative field of an `H¹` element, in the zero-order `L²` coefficient carrier. -/
def derivFiniteHs0 (f : ConjugateSymmetricFiniteHs κ 1) : FiniteHs κ 0 :=
  (finiteHsZeroEquivLp κ).symm ⟨derivCoeff f, memℓp_derivCoeff f⟩

theorem derivFiniteHs0_coeff (f : ConjugateSymmetricFiniteHs κ 1) (p : κ × ℤ) :
    (derivFiniteHs0 f) p = derivCoeff f p := by
  rw [derivFiniteHs0, finiteHsZeroEquivLp_symm_apply]

theorem derivFiniteHs0_mem (f : ConjugateSymmetricFiniteHs κ 1) :
    derivFiniteHs0 f ∈ ConjugateSymmetricFiniteHs κ 0 := by
  intro p
  rw [derivFiniteHs0_coeff, derivFiniteHs0_coeff]
  simp only [derivCoeff]
  rw [f.2 p, map_mul, map_mul, Complex.conj_I]
  simp only [map_intCast]
  push_cast
  ring

/-- The intrinsic angular-derivative boundary field of the `H¹` element `f`: an actual real `L²`
field on `∂Σ`. -/
def boundaryAngularDeriv (f : ConjugateSymmetricFiniteHs κ 1) : BoundaryL2 κ :=
  boundaryRealSynthesize ⟨derivFiniteHs0 f, derivFiniteHs0_mem f⟩

/-- `boundaryAngularDeriv f` is the angular derivative of `emb f` in the intrinsic coefficient
sense: its Fourier coefficients are `i·n` times those of the field `emb f`.  Compare
`intrinsic_deriv_coeff_relation`: this is exactly the relation a genuine `C¹` field satisfies. -/
theorem boundaryAngularDeriv_deriv_relation (f : ConjugateSymmetricFiniteHs κ 1) (k : κ) (n : ℤ) :
    fourierCoeff (complexify ((boundaryAngularDeriv f) k)) n =
      Complex.I * (n : ℂ) * fourierCoeff (complexify ((emb f) k)) n := by
  have hD : fourierCoeff (complexify ((boundaryAngularDeriv f) k)) n = derivCoeff f (k, n) := by
    rw [show fourierCoeff (complexify ((boundaryAngularDeriv f) k)) n
          = boundaryFourierLp (boundaryAngularDeriv f) (k, n) from by
            rw [boundaryFourierLp_apply, circleFourierEquiv_apply],
      boundaryAngularDeriv, boundaryFourierLp_boundaryRealSynthesize, finiteHsZeroEquivLp_apply,
      derivFiniteHs0_coeff]
  have hE : fourierCoeff (complexify ((emb f) k)) n = f.1 (k, n) := by
    rw [show fourierCoeff (complexify ((emb f) k)) n = boundaryFourierLp (emb f) (k, n) from by
          rw [boundaryFourierLp_apply, circleFourierEquiv_apply],
      emb_apply_synthesis, boundaryFourierLp_boundaryRealSynthesize, finiteHsZeroEquivLp_apply,
      conjugateSymmetricFiniteHsInclusion_apply_coeff]
  rw [hD, hE, derivCoeff]

/-- **The `H¹` carrier is the intrinsic boundary Dirichlet energy.**  For the installed positive
Sobolev source carrier `V = ConjugateSymmetricFiniteHs κ 1`, the carrier norm-square equals the
first-order Dirichlet energy of the synthesized real boundary field `emb f` and its intrinsic angular
derivative `boundaryAngularDeriv f`.  No Fourier-model carrier is assumed on the geometric side: both
`emb f` and `boundaryAngularDeriv f` are actual real `L²` fields on `∂Σ = ⊔_κ S¹`. -/
theorem carrier_norm_sq_eq_dirichlet (f : ConjugateSymmetricFiniteHs κ 1) :
    ‖f‖ ^ 2 = ‖emb f‖ ^ 2 + ‖boundaryAngularDeriv f‖ ^ 2 := by
  have hsum1 : Summable fun p : κ × ℤ => (1 + (p.2 : ℝ) ^ 2) * ‖f.1 p‖ ^ 2 :=
    (summable_finiteHs_weight (s := (1 : ℝ)) f.1).congr (fun p => by rw [Real.rpow_one])
  have hsum0 : Summable fun p : κ × ℤ => ‖f.1 p‖ ^ 2 :=
    hsum1.of_nonneg_of_le (fun p => by positivity)
      (fun p => le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_nonneg (p.2 : ℝ)]))
  have hsumD : Summable fun p : κ × ℤ => (p.2 : ℝ) ^ 2 * ‖f.1 p‖ ^ 2 :=
    hsum1.of_nonneg_of_le (fun p => by positivity)
      (fun p => mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.2 : ℝ)]) (sq_nonneg _))
  have hL : ‖f‖ ^ 2 = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) * ‖f.1 p‖ ^ 2 := by
    rw [norm_conjugateSymmetric_eq, norm_sq_finiteHs_eq_tsum f.1]
    exact tsum_congr (fun p => by rw [Real.rpow_one])
  have hE : ‖emb f‖ ^ 2 = ∑' p : κ × ℤ, ‖f.1 p‖ ^ 2 := by
    rw [emb_apply_synthesis, norm_boundaryRealSynthesize, norm_sq_finiteHs_eq_tsum]
    exact tsum_congr (fun p => by
      rw [Real.rpow_zero, one_mul, conjugateSymmetricFiniteHsInclusion_apply_coeff])
  have hD : ‖boundaryAngularDeriv f‖ ^ 2 = ∑' p : κ × ℤ, (p.2 : ℝ) ^ 2 * ‖f.1 p‖ ^ 2 := by
    rw [boundaryAngularDeriv, norm_boundaryRealSynthesize, norm_sq_finiteHs_eq_tsum]
    exact tsum_congr (fun p => by
      rw [Real.rpow_zero, one_mul, derivFiniteHs0_coeff, norm_sq_derivCoeff])
  rw [hL, hE, hD, ← Summable.tsum_add hsum0 hsumD]
  exact tsum_congr (fun p => by ring)

end Identification

end SteklovLean.BoundaryCircle.IntrinsicH1

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicH1.circle_dirichlet_norm_sq_eq_weighted_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicH1.circle_dirichlet_norm_sq_eq_weighted_tsum

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicH1.intrinsic_deriv_coeff_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicH1.intrinsic_deriv_coeff_relation

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicH1.boundary_dirichlet_norm_sq_eq_weighted_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicH1.boundary_dirichlet_norm_sq_eq_weighted_tsum

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicH1.boundaryAngularDeriv_deriv_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicH1.boundaryAngularDeriv_deriv_relation

/-- info: 'SteklovLean.BoundaryCircle.IntrinsicH1.carrier_norm_sq_eq_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.IntrinsicH1.carrier_norm_sq_eq_dirichlet

end AxiomCheck
