module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# The distributional Leibniz (cutoff-multiplication) rule — the localization primitive

`SteklovLean.Elliptic` / `SteklovLean.ModelEllipticIterated` / `SteklovLean.ModelSobolevEmbedding`
supply the *whole-space* constant-coefficient interior model: `Δu = g ∈ H^s ⇒ u ∈ H^{s+2}`, its
iteration, and the Sobolev embedding `H^s ↪ C⁰`.  Three prior waves each observed that this model is
**vacuous for global harmonics** (a global harmonic tempered distribution is a polynomial, in no
`H^s`), so it is non-vacuous only after *localization* onto the actual cylinder end: one multiplies a
weak solution `u` by a compactly-supported cutoff `χ` and studies `χ·u`, whose Laplacian is governed
by the **Leibniz / product rule**

  `Δ(χ·u) = (Δχ)·u + 2 ∇χ·∇u + χ·Δu`.

That distributional product rule was the single unanimously-named missing piece: Mathlib has
multiplication of a tempered distribution by a temperate-growth function (`smulLeftCLM`) but **no
distributional Leibniz rule for a derivative or for `Δ`**.  This file supplies it.

* `lineDerivOp_smulLeftCLM` — **the first-order distributional Leibniz / product rule**:
  `∂_{m}(χ·f) = (∂_{m}χ)·f + χ·(∂_{m}f)` for a compactly-supported smooth cutoff `χ` and *every*
  tempered distribution `f`.  (`∂_{m}χ` is the classical directional derivative `x ↦ fderiv ℝ χ x m`.)
* `lineDerivOp_lineDerivOp_smulLeftCLM` — the **second-order single-direction rule**
  `∂_{m}∂_{m}(χ·f) = (∂²_{m}χ)·f + 2·(∂_{m}χ)·(∂_{m}f) + χ·∂²_{m}f`, obtained by applying the
  first-order rule twice.  This is exactly the `Δ`-Leibniz rule along one axis; on the cylinder end
  `ℝ × S¹` the localization cutoff acts in the single longitudinal direction, so this is the concrete
  primitive that carries a cut-off end solution.
* `lineDerivOp_lineDerivOp_smulLeftCLM_mixed` — the corresponding **mixed-direction rule**
  for `∂_n ∂_m`.  This is the form needed for a general matrix-valued principal coefficient,
  rather than only for a diagonal Laplacian.
* `laplacian_smulLeftCLM` — **the full distributional Laplacian Leibniz rule**
  `Δ(χ·f) = (Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f) + χ·Δf` over the standard orthonormal basis
  `b`, assembled from the single-direction rule via `laplacian_eq_sum`.

**Non-vacuity / honesty.**  Each statement is an *identity* quantified over **all** `f : 𝓢'(E, F)`,
with the cutoff hypotheses (`HasCompactSupport χ`, `ContDiff ℝ ∞ χ`) satisfied by a genuine nonzero
bump function (`exists_cutoff_witness`), and the distribution slot satisfied by every Schwartz
function.  There is no unsatisfiable premise, no degenerate carrier, no `.toReal`, no
`∑'`-without-summability.

**LIMITATION (stated before the results).**  This is the localization *primitive*, not the catenoid
closure.  It is the tool that transports a bare weak-`W²·²_δ` **end** solution into a
compactly-supported (hence globally-`H^s`) distribution the whole-space model theorems can consume;
combining it with `Elliptic.memSobolev_of_laplacian` and `ModelSobolevEmbedding` to obtain interior
`C²` regularity on the catenoid end (with the weighted `W²·²_δ` scale and the conformal chart
transport) remains the residual for rows 5/6.  This file does not weight, does not transport across
the chart, and does not by itself close the elliptic-regularity theorem.
-/

open TemperedDistribution FourierTransform MeasureTheory
open Laplacian LineDeriv
open scoped Real SchwartzMap ContDiff

noncomputable section

namespace SteklovLean.ModelLocalizationLeibniz

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Smoothness / growth bookkeeping for the derivatives of a compactly-supported cutoff -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The classical directional derivative of a smooth compactly-supported function is again smooth. -/
theorem contDiff_fderiv_dir {χ : E → ℂ} (hχs : ContDiff ℝ ∞ χ) (m : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ χ x m) :=
  (ContinuousLinearMap.apply ℝ ℂ m).contDiff.comp (hχs.fderiv_right (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The classical directional derivative of a smooth compactly-supported function has compact
support. -/
theorem hasCompactSupport_fderiv_dir {χ : E → ℂ} (hχc : HasCompactSupport χ) (m : E) :
    HasCompactSupport (fun x => fderiv ℝ χ x m) :=
  hχc.fderiv_apply (𝕜 := ℝ) m

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The classical directional derivative of a smooth compactly-supported cutoff has temperate
growth (so it is an admissible multiplier `smulLeftCLM`). -/
theorem hasTemperateGrowth_fderiv_dir {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (m : E) :
    (fun x => fderiv ℝ χ x m).HasTemperateGrowth :=
  (hasCompactSupport_fderiv_dir hχc m).hasTemperateGrowth (contDiff_fderiv_dir hχs m)

/-! ### The Schwartz-level product rule -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Schwartz-level product rule for the directional derivative.**  For a compactly-supported
smooth cutoff `χ` and a Schwartz test function `u`, the line derivative of the pointwise product is
Leibniz: `∂_{m}(χ·u) = (∂_{m}χ)·u + χ·(∂_{m}u)` as Schwartz functions.  This is the pointwise
calculus product rule (`HasFDerivAt.smul`) packaged through `SchwartzMap.smulLeftCLM`. -/
theorem schwartz_lineDerivOp_smulLeftCLM (m : E) {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (u : 𝓢(E, ℂ)) :
    ∂_{m} (SchwartzMap.smulLeftCLM ℂ χ u)
      = SchwartzMap.smulLeftCLM ℂ (fun x => fderiv ℝ χ x m) u
        + SchwartzMap.smulLeftCLM ℂ χ (∂_{m} u) := by
  have hχt : χ.HasTemperateGrowth := hχc.hasTemperateGrowth hχs
  have hdχt : (fun x => fderiv ℝ χ x m).HasTemperateGrowth :=
    hasTemperateGrowth_fderiv_dir hχc hχs m
  ext x
  rw [add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.smulLeftCLM_apply_apply hdχt, SchwartzMap.smulLeftCLM_apply_apply hχt,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcoe : ⇑(SchwartzMap.smulLeftCLM ℂ χ u) = fun y => χ y • (u y) :=
    SchwartzMap.smulLeftCLM_apply hχt u
  have hc : HasFDerivAt χ (fderiv ℝ χ x) x :=
    (hχs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hu : HasFDerivAt (⇑u) (fderiv ℝ u x) x := u.hasFDerivAt x
  have hfd : HasFDerivAt (fun y => χ y • (u y))
      (χ x • fderiv ℝ u x + (fderiv ℝ χ x).smulRight (u x)) x := hc.smul hu
  rw [hcoe, hfd.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, add_comm]

/-! ### The distributional Leibniz rules -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The first-order distributional Leibniz / product rule.**  For a compactly-supported smooth
cutoff `χ` and *every* tempered distribution `f`, the distributional directional derivative of the
product `χ·f` obeys the Leibniz rule:

  `∂_{m}(χ·f) = (∂_{m}χ)·f + χ·(∂_{m}f)`,

where `∂_{m}χ = fun x ↦ fderiv ℝ χ x m` is the classical directional derivative of the cutoff.  This
is the distributional product rule that Mathlib lacked; it is the localization primitive that
transports a cut-off solution into a compactly-supported (globally-`H^s`) distribution. -/
theorem lineDerivOp_smulLeftCLM (m : E) {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (f : 𝓢'(E, F)) :
    ∂_{m} (smulLeftCLM F χ f)
      = smulLeftCLM F (fun x => fderiv ℝ χ x m) f + smulLeftCLM F χ (∂_{m} f) := by
  have hχt : χ.HasTemperateGrowth := hχc.hasTemperateGrowth hχs
  ext u
  simp only [lineDerivOp_apply_apply, add_apply, smulLeftCLM_apply_apply]
  -- goal: f (χ • (-∂ₘu)) = f ((∂ₘχ)•u) + f (- ∂ₘ (χ•u))
  have harg : SchwartzMap.smulLeftCLM ℂ χ (-∂_{m} u)
      = SchwartzMap.smulLeftCLM ℂ (fun x => fderiv ℝ χ x m) u
        + (-∂_{m} (SchwartzMap.smulLeftCLM ℂ χ u)) := by
    rw [map_neg, schwartz_lineDerivOp_smulLeftCLM m hχc hχs u]
    abel
  rw [← map_add]
  exact congrArg _ harg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The second-order, single-direction distributional Leibniz rule** — the `Δ`-Leibniz rule along
one axis.  Applying the first-order rule twice,

  `∂_{m}∂_{m}(χ·f) = (∂²_{m}χ)·f + 2·(∂_{m}χ)·(∂_{m}f) + χ·(∂²_{m}f)`,

where `∂²_{m}χ x = fderiv ℝ (fun y ↦ fderiv ℝ χ y m) x m`.  On the cylinder end `ℝ × S¹` the
localization cutoff acts in the single longitudinal direction, so this identity carries the cut-off
of an end solution. -/
theorem lineDerivOp_lineDerivOp_smulLeftCLM (m : E) {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (f : 𝓢'(E, F)) :
    ∂_{m} (∂_{m} (smulLeftCLM F χ f))
      = smulLeftCLM F (fun x => fderiv ℝ (fun y => fderiv ℝ χ y m) x m) f
        + (2 : ℂ) • smulLeftCLM F (fun x => fderiv ℝ χ x m) (∂_{m} f)
        + smulLeftCLM F χ (∂_{m} (∂_{m} f)) := by
  have hdχc : HasCompactSupport (fun x => fderiv ℝ χ x m) := hasCompactSupport_fderiv_dir hχc m
  have hdχs : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x m) := contDiff_fderiv_dir hχs m
  rw [lineDerivOp_smulLeftCLM m hχc hχs f, lineDerivOp_add,
    lineDerivOp_smulLeftCLM m hdχc hdχs f, lineDerivOp_smulLeftCLM m hχc hχs (∂_{m} f),
    two_smul]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The mixed second-order distributional Leibniz rule.**  For arbitrary directions `m` and
`n`, applying the first-order rule twice gives

  `∂_n ∂_m (χ f) = (∂_n ∂_m χ) f + (∂_m χ) ∂_n f
      + (∂_n χ) ∂_m f + χ ∂_n ∂_m f`.

Unlike the single-direction specialization above, this statement retains both cross terms
separately.  It is therefore the localization identity required by a general (possibly
nondiagonal) frozen principal matrix. -/
theorem lineDerivOp_lineDerivOp_smulLeftCLM_mixed (m n : E) {χ : E → ℂ}
    (hχc : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ) (f : 𝓢'(E, F)) :
    ∂_{n} (∂_{m} (smulLeftCLM F χ f))
      = smulLeftCLM F
          (fun x => fderiv ℝ (fun y => fderiv ℝ χ y m) x n) f
        + smulLeftCLM F (fun x => fderiv ℝ χ x m) (∂_{n} f)
        + smulLeftCLM F (fun x => fderiv ℝ χ x n) (∂_{m} f)
        + smulLeftCLM F χ (∂_{n} (∂_{m} f)) := by
  have hdmχc : HasCompactSupport (fun x => fderiv ℝ χ x m) :=
    hasCompactSupport_fderiv_dir hχc m
  have hdmχs : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x m) :=
    contDiff_fderiv_dir hχs m
  rw [lineDerivOp_smulLeftCLM m hχc hχs f, lineDerivOp_add,
    lineDerivOp_smulLeftCLM n hdmχc hdmχs f,
    lineDerivOp_smulLeftCLM n hχc hχs (∂_{m} f)]
  abel

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The full distributional Laplacian Leibniz rule.**  Over the standard orthonormal basis `b` of
`E`,

  `Δ(χ·f) = (Σᵢ ∂²_{bᵢ}χ)·f + 2·Σᵢ (∂_{bᵢ}χ)·(∂_{bᵢ}f) + χ·Δf`,

the distributional form of `Δ(χ·u) = (Δχ)·u + 2 ∇χ·∇u + χ·Δu`, assembled from the single-direction
rule through `laplacian_eq_sum`.  This is the cutoff-multiplication estimate for the Laplacian, the
localization primitive named by three prior waves. -/
theorem laplacian_smulLeftCLM {χ : E → ℂ} (hχc : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (f : 𝓢'(E, F)) :
    Δ (smulLeftCLM F χ f)
      = smulLeftCLM F
          (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E i)) f
        + (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (stdOrthonormalBasis ℝ E i))
            (∂_{stdOrthonormalBasis ℝ E i} f)
        + smulLeftCLM F χ (Δ f) := by
  classical
  set b := stdOrthonormalBasis ℝ E with hb
  rw [laplacian_eq_sum b, laplacian_eq_sum b f]
  -- expand each single-direction second derivative
  have hstep : ∀ i, ∂_{b i} (∂_{b i} (smulLeftCLM F χ f))
      = smulLeftCLM F (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)) f
        + (2 : ℂ) • smulLeftCLM F (fun x => fderiv ℝ χ x (b i)) (∂_{b i} f)
        + smulLeftCLM F χ (∂_{b i} (∂_{b i} f)) :=
    fun i => lineDerivOp_lineDerivOp_smulLeftCLM (b i) hχc hχs f
  rw [Finset.sum_congr rfl (fun i _ => hstep i)]
  -- distribute the three grouped sums
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)).HasTemperateGrowth :=
    fun i _ => hasTemperateGrowth_fderiv_dir (hasCompactSupport_fderiv_dir hχc (b i))
      (contDiff_fderiv_dir hχs (b i)) (b i)
  have hsum1 : (∑ i, smulLeftCLM F (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)) f)
      = smulLeftCLM F (fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i)) f := by
    rw [← sum_apply, ← smulLeftCLM_sum hg]
  have hsum3 : (∑ i, smulLeftCLM F χ (∂_{b i} (∂_{b i} f)))
      = smulLeftCLM F χ (∑ i, ∂_{b i} (∂_{b i} f)) := (map_sum _ _ _).symm
  have hsum2 : (∑ i, (2 : ℂ) • smulLeftCLM F (fun x => fderiv ℝ χ x (b i)) (∂_{b i} f))
      = (2 : ℂ) • ∑ i, smulLeftCLM F (fun x => fderiv ℝ χ x (b i)) (∂_{b i} f) :=
    (Finset.smul_sum).symm
  rw [hsum1, hsum2, hsum3]

/-! ### Non-vacuity: the cutoff hypotheses are satisfied by a genuine nonzero bump -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Non-vacuity of the cutoff hypotheses.**  On any finite-dimensional inner-product space there is
a genuine *nonzero* compactly-supported smooth `χ : E → ℂ` — a bump function — satisfying the
hypotheses `HasCompactSupport χ` and `ContDiff ℝ ∞ χ` of every Leibniz rule above.  So those rules
are non-vacuous: their conclusion is an identity that holds for a non-degenerate cutoff (and for
*every* tempered distribution `f`, in particular every Schwartz function). -/
theorem exists_cutoff_witness :
    ∃ χ : E → ℂ, HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧ χ ≠ 0 := by
  let f : ContDiffBump (0 : E) := default
  have hcs : HasCompactSupport (⇑f) := f.hasCompactSupport
  have hcd : ContDiff ℝ ∞ (⇑f) := f.contDiff
  refine ⟨Complex.ofReal ∘ ⇑f, hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero,
    Complex.ofRealCLM.contDiff.comp hcd, ?_⟩
  intro h
  have hz : Complex.ofReal (f 0) = (0 : E → ℂ) 0 := congrFun h 0
  rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)] at hz
  simp at hz

end SteklovLean.ModelLocalizationLeibniz

section AxiomCheck
open SteklovLean.ModelLocalizationLeibniz

/-- info: 'SteklovLean.ModelLocalizationLeibniz.contDiff_fderiv_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.contDiff_fderiv_dir

/-- info: 'SteklovLean.ModelLocalizationLeibniz.hasCompactSupport_fderiv_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.hasCompactSupport_fderiv_dir

/-- info: 'SteklovLean.ModelLocalizationLeibniz.hasTemperateGrowth_fderiv_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.hasTemperateGrowth_fderiv_dir

/-- info: 'SteklovLean.ModelLocalizationLeibniz.schwartz_lineDerivOp_smulLeftCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.schwartz_lineDerivOp_smulLeftCLM

/-- info: 'SteklovLean.ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM

/-- info: 'SteklovLean.ModelLocalizationLeibniz.lineDerivOp_lineDerivOp_smulLeftCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.lineDerivOp_lineDerivOp_smulLeftCLM

/-- info: 'SteklovLean.ModelLocalizationLeibniz.lineDerivOp_lineDerivOp_smulLeftCLM_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.lineDerivOp_lineDerivOp_smulLeftCLM_mixed

/-- info: 'SteklovLean.ModelLocalizationLeibniz.laplacian_smulLeftCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.laplacian_smulLeftCLM

/-- info: 'SteklovLean.ModelLocalizationLeibniz.exists_cutoff_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ModelLocalizationLeibniz.exists_cutoff_witness

end AxiomCheck
