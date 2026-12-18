module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RiemannianVolume
public import SteklovLean.WeightedLp
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# A negative result: the pointwise differential does not define `W^{1,2}`

This file records a **failed** construction, deliberately, so that it is not attempted again.

The obvious way to add the `j = 1` term of the weighted Sobolev norm

  `N(f) = INT |f|^2 rho^(2d) dV + INT |df|_g^2 rho^(2d+2) dV`

is to read the pointwise `g`-norm of `df` as the fibre norm of Mathlib's `mfderiv`.  Everything
about that compiles, and the exponents come out right: section 6.1 checks the `2d` / `2d+2`
shift by `rfl`, and confirms that the `j=1` term at `d` is exactly the `j=0` term at `d+1`, so
one derivative buys exactly one power of `rho`.  The resulting predicate is perfectly well
defined.

**It is not the Sobolev space.**  `mfderiv` is *defined to be zero* wherever the function fails
to be differentiable, so the gradient term imposes no condition at all on a badly behaved
function.  Section 6.2 compiles the witness: the Heaviside step on `Set.Icc (0:R) 1` satisfies
`MemW12Pointwise` for every `d`, with gradient term identically `0`.  Three consequences, each
fatal on its own:

* the set is **strictly larger** than the Sobolev space;
* it is **not invariant under modification on a null set** -- adding the indicator of the
  rationals destroys differentiability everywhere and thereby zeroes the gradient term -- so it
  does not descend to a space of `L^2` classes and cannot be quotiented, which blocks
  completeness, the Hilbert structure, Rellich-Kondrachov and Fredholm theory, i.e. everything
  downstream;
* it is **not a linear subspace**: with `w x = sqrt x`, both `w + 1_Q` and `-1_Q` are members
  while their sum `w` is not.

## What would be needed instead

Either a weak (distributional) derivative -- Mathlib has none on a manifold, `weakDeriv` has
zero hits anywhere -- or the Meyers-Serrin route, defining the space as the closure of the
differentiable functions of finite norm inside `L^2_d (+) L^2_{d+1}`, which avoids weak
derivatives entirely and is the honest next construction.

## What survives, and is reusable

Sections 1-5 are sound and independent of the failure: the weight `rho^s` at arbitrary real
exponent including negative ones, the named Riemannian measure, the pointwise `g`-norm of the
differential *for differentiable functions*, and a genuine two-chart witness on `Icc (0:R) 1`.
Sections 6.5 and 6.6 show the `j = 0` scale is non-trivial: an explicit function outside it, and
a function whose membership genuinely changes with `d`.
-/

open MeasureTheory Bundle
open scoped ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.Pointwise

/-! ## 1.  The weights `ρ^s`, at arbitrary real exponent -/

section Weight

variable {α : Type*} [MeasurableSpace α]

/-- The weight `ρ^s` as an `ℝ≥0∞`-valued density.  On `{ρ > 0}` — the only locus where the
definition is meant to be read — it is `ENNReal.ofReal (ρ x ^ s)`, see `wt_eq_ofReal_rpow`. -/
def wt (rho : α → ℝ) (s : ℝ) : α → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (rho x)) ^ s

omit [MeasurableSpace α] in
@[simp] theorem wt_apply (rho : α → ℝ) (s : ℝ) (x : α) :
    wt rho s x = (ENNReal.ofReal (rho x)) ^ s := rfl

theorem measurable_wt {rho : α → ℝ} (h : Measurable rho) (s : ℝ) : Measurable (wt rho s) :=
  (ENNReal.continuous_rpow_const (y := s)).measurable.comp h.ennreal_ofReal

omit [MeasurableSpace α] in
/-- On the positive locus the `ℝ≥0∞`-side definition agrees with the real `ρ^s`. -/
theorem wt_eq_ofReal_rpow {rho : α → ℝ} {x : α} (h : 0 < rho x) (s : ℝ) :
    wt rho s x = ENNReal.ofReal (rho x ^ s) := by
  rw [wt_apply, ENNReal.ofReal_rpow_of_pos h]

omit [MeasurableSpace α] in
theorem wt_pos {rho : α → ℝ} {x : α} (h : 0 < rho x) (s : ℝ) : 0 < wt rho s x := by
  rw [wt_eq_ofReal_rpow h]
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h s)

omit [MeasurableSpace α] in
theorem wt_ne_top {rho : α → ℝ} {x : α} (h : 0 < rho x) (s : ℝ) : wt rho s x ≠ ⊤ := by
  rw [wt_eq_ofReal_rpow h]; exact ENNReal.ofReal_ne_top

omit [MeasurableSpace α] in
@[simp] theorem wt_one (s : ℝ) : wt (fun _ : α ↦ (1:ℝ)) s = fun _ ↦ 1 := by
  funext x; simp [wt_apply]

omit [MeasurableSpace α] in
/-- **Comparable weights, at every real exponent.**  From `c₁ ρ' ≤ ρ ≤ c₂ ρ'` pointwise one gets
`wt ρ s ≤ C • wt ρ' s` for *every* real `s`, the sign of `s` deciding which of the two
inequalities is used.  This is what makes the (for `δ < 0`, negative) exponents `2δ + 2j`
harmless. -/
theorem wt_le_smul_wt {rho rho' : α → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpos : ∀ x, 0 < rho' x) (h₁ : ∀ x, c₁ * rho' x ≤ rho x) (h₂ : ∀ x, rho x ≤ c₂ * rho' x)
    (s : ℝ) :
    wt rho s ≤ (ENNReal.ofReal (max (c₁ ^ s) (c₂ ^ s))) • wt rho' s := by
  intro x
  have hp' : 0 < rho' x := hpos x
  have hp : 0 < rho x := lt_of_lt_of_le (mul_pos hc₁ hp') (h₁ x)
  set Mx : ℝ := max (c₁ ^ s) (c₂ ^ s) with hMx
  have hMpos : 0 < Mx := lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁ s) (le_max_left _ _)
  have key : rho x ^ s ≤ Mx * rho' x ^ s := by
    rcases le_total 0 s with hs | hs
    · calc rho x ^ s ≤ (c₂ * rho' x) ^ s := Real.rpow_le_rpow hp.le (h₂ x) hs
        _ = c₂ ^ s * rho' x ^ s := Real.mul_rpow hc₂.le hp'.le
        _ ≤ Mx * rho' x ^ s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hp' s).le
    · calc rho x ^ s ≤ (c₁ * rho' x) ^ s :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hp') (h₁ x) hs
        _ = c₁ ^ s * rho' x ^ s := Real.mul_rpow hc₁.le hp'.le
        _ ≤ Mx * rho' x ^ s :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hp' s).le
  have hEN : ENNReal.ofReal (rho x ^ s) ≤ ENNReal.ofReal Mx * ENNReal.ofReal (rho' x ^ s) := by
    rw [← ENNReal.ofReal_mul hMpos.le]
    exact ENNReal.ofReal_le_ofReal key
  rw [wt_eq_ofReal_rpow hp, Pi.smul_apply, wt_eq_ofReal_rpow hp', smul_eq_mul]
  exact hEN

/-- The `L²` seminorm squared of the `w`-weighted measure IS the weighted integral
`∫ |f|² w`. -/
theorem eLpNorm_two_sq (μ : Measure α) {f : α → ℝ} (hf : Measurable f) {w : α → ℝ≥0∞}
    (hw : Measurable w) :
    (eLpNorm f 2 (μ.withDensity w)) ^ (2:ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) * w x ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  rw [← ENNReal.rpow_mul]
  norm_num
  rw [lintegral_withDensity_eq_lintegral_mul μ hw (hf.enorm.pow_const 2)]
  simp only [Pi.mul_apply]
  exact lintegral_congr fun x ↦ mul_comm _ _

end Weight

/-! ## 2.  The Riemannian volume measure, named -/

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Riemannian volume measure `dV_g`**, named.  The package proves it exists and is unique;
this is the chosen one.  It has no computational content: everything about it must come from
`riemannianMeasure_restrict` or `eq_riemannianMeasure`. -/
def riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) :
    Measure M :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose

/-- Its defining property: in every chart it is `√det g · μ`. -/
theorem riemannianMeasure_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) :
    (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (SteklovLean.riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.1 x

/-- Uniqueness, in the form one uses it: any measure with the chart property IS this one. -/
theorem eq_riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (ν : Measure M)
    (hν : ∀ x : M, ν.restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (SteklovLean.riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source) :
    ν = riemannianMeasure (M := M) I μ b :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.2 ν hν

end Volume

/-! ## 3.  The pointwise `g`-norm of the differential -/

section Diff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- **`|df|_g`**, the fibrewise dual norm of the differential of a real-valued function, taken in
the Riemannian metric of the tangent bundle.  `mvfderiv` lands in `TangentSpace I x →L[ℝ] ℝ`
with `ℝ`'s own norm, unlike `mfderiv I 𝓘(ℝ,ℝ)`. -/
def dfNorm (f : M → ℝ) (x : M) : ℝ := ‖mvfderiv I f x‖

omit [IsManifold I 1 M] in
theorem dfNorm_nonneg (f : M → ℝ) (x : M) : 0 ≤ dfNorm I f x := norm_nonneg (mvfderiv I f x)

omit [IsManifold I 1 M] in
@[simp] theorem dfNorm_const (c : ℝ) : dfNorm I (fun _ : M ↦ c) = fun _ ↦ 0 := by
  funext x
  show ‖mvfderiv I (fun _ : M ↦ c) x‖ = 0
  rw [mvfderiv_const]
  exact @norm_zero (TangentSpace I x →L[ℝ] ℝ) _

omit [IsManifold I 1 M] in
@[simp] theorem dfNorm_neg (f : M → ℝ) : dfNorm I (-f) = dfNorm I f := by
  funext x
  show ‖mvfderiv I (-f) x‖ = ‖mvfderiv I f x‖
  rw [mvfderiv_neg]
  exact norm_neg (mvfderiv I f x)

omit [IsManifold I 1 M] in
/-- The triangle inequality for `|d(f+g)|_g`, at a point where both are differentiable. -/
theorem dfNorm_add_le {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    dfNorm I (f + g) x ≤ dfNorm I f x + dfNorm I g x := by
  unfold dfNorm
  rw [mvfderiv_add hf hg]
  exact norm_add_le (mvfderiv I f x) (mvfderiv I g x)

omit [IsManifold I 1 M] in
/-- **Riesz.**  If the vector field `X` represents `df` at `x`, the fibre norms agree.  Proved
through `innerSL_apply_norm`, so no completeness of the fibre is required. -/
theorem dfNorm_eq_of_representative {f : M → ℝ} {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ∀ w : TangentSpace I x, mvfderiv I f x w = ⟪X x, w⟫) :
    dfNorm I f x = ‖X x‖ := by
  unfold dfNorm
  rw [show (mvfderiv I f x) = (innerSL ℝ (X x)) from by ext w; exact hX w]
  exact innerSL_apply_norm ℝ (X x)

variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- **Regularity of `|df|_g`, discharged.**  If `df` is represented by a continuous vector field
— i.e. `f` has a continuous gradient — then `x ↦ |df|_g(x)` is continuous.  Mathlib has no
lemma giving continuity of the norm of a section of a Riemannian bundle; this derives it from
`Continuous.inner_bundle`. -/
theorem continuous_dfNorm_of_representative {f : M → ℝ} {X : ∀ x : M, TangentSpace I x}
    (hcont : Continuous (fun x : M ↦
      (TotalSpace.mk' E x (X x) : TotalSpace E (fun x : M ↦ TangentSpace I x))))
    (hX : ∀ (x : M) (w : TangentSpace I x), mvfderiv I f x w = ⟪X x, w⟫) :
    Continuous (dfNorm I f) := by
  have h1 : Continuous fun x : M ↦ ⟪X x, X x⟫ := hcont.inner_bundle hcont
  have h2 : Continuous fun x : M ↦ ‖X x‖ := by
    simp only [norm_eq_sqrt_real_inner]
    exact h1.sqrt
  exact h2.congr (fun x ↦ (dfNorm_eq_of_representative I (hX x)).symm)

/-- The measurable version: what the weighted-`L²` machinery actually consumes. -/
theorem measurable_dfNorm_of_representative [MeasurableSpace M] [BorelSpace M]
    {f : M → ℝ} {X : ∀ x : M, TangentSpace I x}
    (hcont : Continuous (fun x : M ↦
      (TotalSpace.mk' E x (X x) : TotalSpace E (fun x : M ↦ TangentSpace I x))))
    (hX : ∀ (x : M) (w : TangentSpace I x), mvfderiv I f x w = ⟪X x, w⟫) :
    Measurable (dfNorm I f) :=
  (continuous_dfNorm_of_representative I hcont hX).measurable

end Diff

/-! ## 4.  The spaces `W^{0,2}_δ` and `W^{1,2}_δ` -/

section Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- `f ∈ W^{0,2}_δ`: `∫ |f|² ρ^{2δ} dV_g < ∞`. -/
def MemW02 (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : Prop :=
  MemLp f 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ)))

/-- **`f ∈ W^{1,2}_δ`**: `∫ |f|² ρ^{2δ} dV_g + ∫ |df|²_g ρ^{2δ+2} dV_g < ∞`.

Note the exponents: `2δ` on the `j = 0` term and `2δ + 2` on the `j = 1` term — the weight RISES
with the derivative order. -/
def MemW12Pointwise (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : Prop :=
  MemW02 I μ b rho δ f ∧
    MemLp (dfNorm I f) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))

/-- The squared `W^{1,2}_δ` norm. -/
def w12PointwiseNormSq (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : ℝ≥0∞ :=
  (eLpNorm f 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ)))) ^ (2:ℝ)
    + (eLpNorm (dfNorm I f) 2
        ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))) ^ (2:ℝ)

/-- **The definition is the dissertation's norm.**  The `Lp`-of-`withDensity` reading of
`w12PointwiseNormSq` really is `∫ |f|² ρ^{2δ} dV_g + ∫ |df|²_g ρ^{2δ+2} dV_g`, with the RISEN
exponent on the gradient term. -/
theorem w12PointwiseNormSq_eq_lintegral {rho : M → ℝ} (hrho : Measurable rho) (δ : ℝ) {f : M → ℝ}
    (hf : Measurable f) (hdf : Measurable (dfNorm I f)) :
    w12PointwiseNormSq I μ b rho δ f
      = (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x ∂(riemannianMeasure (M := M) I μ b))
        + ∫⁻ x, ‖dfNorm I f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ + 2) x
            ∂(riemannianMeasure (M := M) I μ b) := by
  rw [w12PointwiseNormSq, eLpNorm_two_sq _ hf (measurable_wt hrho _),
    eLpNorm_two_sq _ hdf (measurable_wt hrho _)]

/-- **The embedding `W^{1,2}_δ ↪ W^{0,2}_δ`.** -/
theorem MemW12Pointwise.memW02 {rho : M → ℝ} {δ : ℝ} {f : M → ℝ} (h : MemW12Pointwise I μ b rho δ f) :
    MemW02 I μ b rho δ f := h.1

theorem MemW12Pointwise.zero {rho : M → ℝ} (δ : ℝ) : MemW12Pointwise I μ b rho δ (fun _ ↦ (0:ℝ)) := by
  refine ⟨MemLp.zero', ?_⟩
  rw [show dfNorm I (fun _ : M ↦ (0:ℝ)) = fun _ ↦ (0:ℝ) from dfNorm_const I 0]
  exact MemLp.zero'

theorem MemW12Pointwise.neg {rho : M → ℝ} {δ : ℝ} {f : M → ℝ} (h : MemW12Pointwise I μ b rho δ f) :
    MemW12Pointwise I μ b rho δ (-f) := by
  refine ⟨h.1.neg, ?_⟩
  rw [dfNorm_neg]
  exact h.2

/-- **`W^{1,2}_δ` is closed under addition.**  The differentiability hypotheses are what make
`d(f+g) = df + dg` available; the measurability hypothesis is the one Mathlib cannot supply
(see the module docstring). -/
theorem MemW12Pointwise.add {rho : M → ℝ} {δ : ℝ} {f g : M → ℝ}
    (hf : MemW12Pointwise I μ b rho δ f) (hg : MemW12Pointwise I μ b rho δ g)
    (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hmeas : AEStronglyMeasurable (dfNorm I (f + g))
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))) :
    MemW12Pointwise I μ b rho δ (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine MemLp.of_le (hf.2.add hg.2) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : ‖dfNorm I (f + g) x‖ = dfNorm I (f + g) x :=
    Real.norm_of_nonneg (dfNorm_nonneg I _ x)
  have h2 : dfNorm I f x + dfNorm I g x ≤ ‖(dfNorm I f + dfNorm I g) x‖ := by
    rw [Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (dfNorm_nonneg I f x) (dfNorm_nonneg I g x))]
  rw [h1]
  exact le_trans (dfNorm_add_le I (hfd x) (hgd x)) h2

/-- **Comparable weights define the same `W^{1,2}_δ`.**  Both the `2δ` and the `2δ + 2` term are
transported, so the space really is independent of the admissible choice of `ρ`. -/
theorem memW12Pointwise_congr_of_comparable {rho rho' : M → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpos : ∀ x, 0 < rho' x) (h₁ : ∀ x, c₁ * rho' x ≤ rho x) (h₂ : ∀ x, rho x ≤ c₂ * rho' x)
    (δ : ℝ) (f : M → ℝ) :
    MemW12Pointwise I μ b rho δ f ↔ MemW12Pointwise I μ b rho' δ f := by
  -- the reversed comparability
  have hposρ : ∀ x, 0 < rho x := fun x ↦ lt_of_lt_of_le (mul_pos hc₁ (hpos x)) (h₁ x)
  have e1 : ∀ x, (1/c₂) * rho x ≤ rho' x := fun x ↦ by
    calc (1/c₂) * rho x ≤ (1/c₂) * (c₂ * rho' x) :=
          mul_le_mul_of_nonneg_left (h₂ x) (by positivity)
      _ = rho' x := by field_simp
  have e2 : ∀ x, rho' x ≤ (1/c₁) * rho x := fun x ↦ by
    calc rho' x = (1/c₁) * (c₁ * rho' x) := by field_simp
      _ ≤ (1/c₁) * rho x := mul_le_mul_of_nonneg_left (h₁ x) (by positivity)
  have key : ∀ s : ℝ, ∀ (h : M → ℝ),
      MemLp h 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho s))
        ↔ MemLp h 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho' s)) := by
    intro s h
    refine memLp_withDensity_congr_of_le_smul (c := ENNReal.ofReal (max (c₁ ^ s) (c₂ ^ s)))
      (c' := ENNReal.ofReal (max ((1/c₂) ^ s) ((1/c₁) ^ s))) ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · exact wt_le_smul_wt hc₁ hc₂ hpos h₁ h₂ s
    · exact wt_le_smul_wt (by positivity) (by positivity) hposρ e1 e2 s
  exact and_congr (key (2 * δ) f) (key (2 * δ + 2) (dfNorm I f))

end Space

/-! ## 5.  Non-vacuity: the scale on `Set.Icc (0:ℝ) 1`

The manifold has two provably distinct charts (`SteklovLean.charts_ne`), so the cocycle
hypothesis behind the measure is genuinely exercised. -/

namespace Icc

open REF

attribute [local instance] REF.RBstd

/-- The Riemannian volume measure of the flat metric on `Icc 0 1`. -/
abbrev νIcc : Measure MI := riemannianMeasure (M := MI) (𝓡∂ 1) (volume : Measure E1) b1

/-- **The coordinate formula for the named measure.**  Obtained from the package's existence
statement and transported to `riemannianMeasure` by uniqueness. -/
theorem νIcc_apply (x : MI) (s : Set MI) (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (EuclideanHalfSpace 1) x).source) :
    νIcc s = ∫⁻ y in extChartAt (𝓡∂ 1) x '' s,
      SteklovLean.riemannianChartDensity (𝓡∂ 1) b1 x y ∂(volume : Measure E1) := by
  obtain ⟨ν, hrestr, happly⟩ :=
    SteklovLean.exists_riemannianMeasure_apply (M := MI) (𝓡∂ 1) (volume : Measure E1) b1
  have hEq : ν = νIcc :=
    eq_riemannianMeasure (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 ν fun y ↦ by
      rw [← SteklovLean.chartPullback_eq]; exact hrestr y
  rw [← hEq]
  exact happly x s hs hsub

/-- The `νIcc`-mass of the left chart source is the Lebesgue mass of its chart image. -/
theorem νIcc_Lsrc : νIcc RefIcc.Lsrc = volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc) := by
  have himg : extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc
      ⊆ (extChartAt (𝓡∂ 1) (⊥ : MI)).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt (𝓡∂ 1) (⊥ : MI)).map_source (by rwa [extChartAt_source])
  rw [νIcc_apply (⊥ : MI) RefIcc.Lsrc RefIcc.isOpen_Lsrc.measurableSet (subset_refl _),
    ← setLIntegral_one]
  exact setLIntegral_congr_fun
    (SteklovLean.measurableSet_extChartAt_image (I := 𝓡∂ 1) (⊥ : MI)
      RefIcc.isOpen_Lsrc.measurableSet (subset_refl _))
    (fun y hy => dens_std_target (⊥ : MI) (himg hy))

/-- **The named measure is not the zero measure.** -/
theorem riemannianMeasure_univ_pos : 0 < νIcc Set.univ := by
  have h2 : 0 < volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc) :=
    lt_of_lt_of_le
      (SteklovLean.isOpen_Sopen.measure_pos volume SteklovLean.Sopen_nonempty)
      (measure_mono RefIcc.Sopen_subset_image)
  exact lt_of_lt_of_le (νIcc_Lsrc ▸ h2) (measure_mono (Set.subset_univ _))

/-- The left chart image is contained in the closed unit ball of `E1`. -/
theorem image_Lsrc_subset_ball :
    extChartAt (𝓡∂ 1) (⊥ : MI) '' RefIcc.Lsrc ⊆ Metric.closedBall (0 : E1) 1 := by
  rintro _ ⟨p, hp, rfl⟩
  have hx : ((⊥ : MI) : ℝ) < 1 := by norm_num
  rw [RefIcc.extL (⊥ : MI) hx p]
  have hp01 : (p : ℝ) ∈ Set.Icc (0:ℝ) 1 := p.2
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h : ∑ i : Fin 1, ‖(WithLp.toLp 2 (fun _ : Fin 1 => (p : ℝ))).ofLp i‖ ^ 2 = ((p:ℝ))^2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_sq hp01.1]
  exact hp01.2

/-- `Icc 0 1` is covered by the left chart source together with the endpoint `1`. -/
theorem univ_subset : (Set.univ : Set MI) ⊆ RefIcc.Lsrc ∪ {(⊤ : MI)} := by
  intro p _
  rcases lt_or_ge (p : ℝ) 1 with h | h
  · left
    rw [RefIcc.Lsrc, SteklovLean.chart_bot]
    exact h
  · right
    have hp1 : (p : ℝ) = 1 := le_antisymm p.2.2 h
    exact Set.mem_singleton_iff.mpr (Subtype.ext (by rw [hp1]; rfl))

/-- **The named measure is finite.**  (`Icc 0 1` has unit length.) -/
theorem riemannianMeasure_univ_lt_top : νIcc Set.univ < ⊤ := by
  have hLtop : νIcc RefIcc.Lsrc < ⊤ := by
    rw [νIcc_Lsrc]
    exact lt_of_le_of_lt (measure_mono image_Lsrc_subset_ball) measure_closedBall_lt_top
  have hTop : νIcc {(⊤ : MI)} = 0 := by
    rw [νIcc_apply (⊤ : MI) {(⊤ : MI)} (measurableSet_singleton _) (by
        rintro q hq
        rw [Set.mem_singleton_iff] at hq
        subst hq
        exact mem_chart_source _ _), Set.image_singleton]
    exact setLIntegral_measure_zero _ _ (measure_singleton _)
  calc νIcc Set.univ ≤ νIcc (RefIcc.Lsrc ∪ {(⊤:MI)}) := measure_mono univ_subset
    _ ≤ νIcc RefIcc.Lsrc + νIcc {(⊤:MI)} := measure_union_le _ _
    _ < ⊤ := by rw [hTop, add_zero]; exact hLtop

instance : IsFiniteMeasure νIcc := ⟨riemannianMeasure_univ_lt_top⟩

/-- With `ρ ≡ 1` the weighted measure is the Riemannian measure itself, at every exponent. -/
theorem withDensity_wt_one (s : ℝ) :
    νIcc.withDensity (wt (fun _ : MI ↦ (1:ℝ)) s) = νIcc := by
  rw [wt_one]
  exact withDensity_one

/-- **The space is instantiated, and it is not the zero space.**  On the two-chart manifold with
corners `Icc 0 1`, with `ρ ≡ 1`, the constant function `1` lies in `W^{1,2}_δ` for every `δ`. -/
theorem memW12Pointwise_one (δ : ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ (fun _ ↦ (1:ℝ)) := by
  constructor
  · show MemLp (fun _ : MI ↦ (1:ℝ)) 2 (νIcc.withDensity (wt (fun _ : MI ↦ (1:ℝ)) (2 * δ)))
    rw [withDensity_wt_one]
    exact memLp_const _
  · rw [dfNorm_const]
    show MemLp (fun _ : MI ↦ (0:ℝ)) 2 (νIcc.withDensity (wt (fun _ : MI ↦ (1:ℝ)) (2 * δ + 2)))
    rw [withDensity_wt_one]
    exact MemLp.zero'

/-- and that element is not the zero element: `1` is not a.e. zero, because the measure has
positive total mass. -/
theorem one_not_aeEq_zero : ¬ ((fun _ : MI ↦ (1:ℝ)) =ᵐ[νIcc] 0) := by
  intro h
  rw [Filter.EventuallyEq, ae_iff] at h
  simp only [Pi.zero_apply, one_ne_zero, not_false_iff, Set.ofPred_true] at h
  exact absurd h (ne_of_gt riemannianMeasure_univ_pos)

theorem memW12Pointwise_zero (δ : ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ (fun _ ↦ (0:ℝ)) :=
  MemW12Pointwise.zero (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 δ


/-! ## 6.  Why this is NOT the Sobolev space -/

section Refute

/-! ### 6.1  Definitional unfolding: the exponents really are `2δ` (j=0) and `2δ+2` (j=1). -/

theorem memW12Pointwise_unfold (rho : MI → ℝ) (δ : ℝ) (f : MI → ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rho δ f ↔
      (MemLp f 2 (νIcc.withDensity (wt rho (2 * δ))) ∧
        MemLp (dfNorm (𝓡∂ 1) f) 2 (νIcc.withDensity (wt rho (2 * δ + 2)))) := Iff.rfl

/-- The `j = 1` term at parameter `δ` is exactly the `j = 0` term at parameter `δ + 1`:
one covariant derivative costs exactly one power of `ρ`, and the weight exponent RISES to pay for
it, so that both terms of the norm impose the same admissibility threshold on a mode `r^α`.  That
is the dissertation's convention (`∑_j ∫ |∇^j f|² ρ^{2δ+2j}`) and the reason the shift is `+`. -/
theorem gradient_term_is_W02_at_delta_add_one (rho : MI → ℝ) (δ : ℝ) (f : MI → ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rho δ f ↔
      (MemW02 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rho δ f ∧
        MemW02 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rho (δ + 1) (dfNorm (𝓡∂ 1) f)) := by
  unfold MemW12Pointwise MemW02
  rw [show 2 * (δ + 1) = 2 * δ + 2 by ring]

/-! ### 6.2  The gradient term is JUNK-VALUED. -/

theorem dfNorm_zero_of_not_mdiff {f : MI → ℝ} {x : MI}
    (h : ¬ MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f x) : dfNorm (𝓡∂ 1) f x = 0 := by
  unfold dfNorm mvfderiv
  rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero]
  exact @norm_zero (TangentSpace (𝓡∂ 1) x →L[ℝ] ℝ) _

theorem dfNorm_zero_of_locally_const {f : MI → ℝ} {x : MI} {c : ℝ}
    (h : f =ᶠ[nhds x] (fun _ ↦ c)) : dfNorm (𝓡∂ 1) f x = 0 := by
  have h0 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f x = 0 := by
    rw [Filter.EventuallyEq.mfderiv_eq h]
    rw [mfderiv_const, ContinuousLinearMap.comp_zero]
  unfold dfNorm mvfderiv
  rw [h0, ContinuousLinearMap.comp_zero]
  exact @norm_zero (TangentSpace (𝓡∂ 1) x →L[ℝ] ℝ) _

/-- The Heaviside step on `Icc 0 1`. -/
def step : MI → ℝ := fun p ↦ if (p : ℝ) < 1/2 then 1 else 0

theorem step_eq_one {p : MI} (h : (p : ℝ) < 1/2) : step p = 1 := by
  simp only [step]; simp; linarith

theorem step_eq_zero {p : MI} (h : ¬ (p : ℝ) < 1/2) : step p = 0 := by
  simp only [step]; simp; linarith [not_lt.1 h]

theorem isOpen_lt_half : IsOpen {q : MI | (q : ℝ) < 1/2} :=
  isOpen_Iio.preimage continuous_subtype_val

theorem isOpen_gt_half : IsOpen {q : MI | 1/2 < (q : ℝ)} :=
  isOpen_Ioi.preimage continuous_subtype_val

theorem not_continuousAt_step {p : MI} (hp : (p : ℝ) = 1/2) : ¬ ContinuousAt step p := by
  intro hc
  have hmem : ∀ n : ℕ, (1/2 - 1/2 * (1/((n : ℝ) + 1))) ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    have h1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0:ℝ) < 1/((n : ℝ) + 1) := by positivity
    have h3 : (1:ℝ)/((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h1]; linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> [linarith; linarith]
  set q : ℕ → MI := fun n ↦ ⟨1/2 - 1/2 * (1/((n : ℝ) + 1)), hmem n⟩ with hqdef
  have hcoe : ∀ n, ((q n : MI) : ℝ) = 1/2 - 1/2 * (1/((n : ℝ) + 1)) := fun _ ↦ rfl
  have hlt : ∀ n, ((q n : MI) : ℝ) < 1/2 := by
    intro n
    rw [hcoe]
    have : (0:ℝ) < 1/2 * (1/((n : ℝ) + 1)) := by positivity
    linarith
  have htend : Filter.Tendsto q Filter.atTop (nhds p) := by
    rw [tendsto_subtype_rng]
    simp only [hcoe, hp]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1:ℝ)/((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (h0.const_mul (1/2 : ℝ))
    simpa using (Filter.Tendsto.sub (tendsto_const_nhds (x := (1/2 : ℝ))) h1)
  have hcomp := hc.tendsto.comp htend
  have hfun : (step ∘ q) = fun _ : ℕ ↦ (1:ℝ) := funext fun n ↦ step_eq_one (hlt n)
  rw [hfun, step_eq_zero (by rw [hp]; norm_num)] at hcomp
  exact absurd (tendsto_nhds_unique hcomp tendsto_const_nhds) (by norm_num)

/-- **The step function has "zero gradient" everywhere**, by junk value at the jump and by
local constancy off it. -/
theorem dfNorm_step (p : MI) : dfNorm (𝓡∂ 1) step p = 0 := by
  rcases lt_trichotomy ((p : ℝ)) (1/2) with h | h | h
  · exact dfNorm_zero_of_locally_const
      (Filter.eventuallyEq_of_mem (isOpen_lt_half.mem_nhds h) fun q hq ↦ step_eq_one hq)
  · exact dfNorm_zero_of_not_mdiff fun hd ↦ not_continuousAt_step h hd.continuousAt
  · exact dfNorm_zero_of_locally_const
      (Filter.eventuallyEq_of_mem (isOpen_gt_half.mem_nhds h)
        fun q hq ↦ step_eq_zero (not_lt.2 (le_of_lt hq)))

theorem measurable_step : Measurable step :=
  Measurable.ite isOpen_lt_half.measurableSet measurable_const measurable_const

/-- **REFUTATION.**  The Heaviside step — which has no `L²` weak derivative — belongs to the
claimed `W^{1,2}_δ` for every `δ`, with weight `ρ ≡ 1`. -/
theorem memW12Pointwise_step (δ : ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ step := by
  constructor
  · show MemLp step 2 (νIcc.withDensity (wt (fun _ : MI ↦ (1:ℝ)) (2 * δ)))
    rw [withDensity_wt_one]
    refine MemLp.of_bound measurable_step.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    unfold step; split <;> simp
  · rw [show dfNorm (𝓡∂ 1) step = fun _ ↦ (0:ℝ) from funext dfNorm_step]
    exact MemLp.zero'

/-! ### 6.3  Quantitative measure of coordinate intervals. -/

/-- `νIcc` on any measurable subset of the left chart source. -/
theorem νIcc_of_subset (s : Set MI) (hs : MeasurableSet s) (hsub : s ⊆ RefIcc.Lsrc) :
    νIcc s = volume (extChartAt (𝓡∂ 1) (⊥ : MI) '' s) := by
  have himg : extChartAt (𝓡∂ 1) (⊥ : MI) '' s ⊆ (extChartAt (𝓡∂ 1) (⊥ : MI)).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt (𝓡∂ 1) (⊥ : MI)).map_source (by rw [extChartAt_source]; exact hsub hp)
  rw [νIcc_apply (⊥ : MI) s hs hsub, ← setLIntegral_one]
  exact setLIntegral_congr_fun
    (SteklovLean.measurableSet_extChartAt_image (I := 𝓡∂ 1) (⊥ : MI) hs hsub)
    (fun y hy => dens_std_target (⊥ : MI) (himg hy))

/-- The coordinate interval `a < p < b` inside `Icc 0 1`. -/
def Iv (a b : ℝ) : Set MI := {p : MI | a < (p : ℝ) ∧ (p : ℝ) < b}

theorem isOpen_Iv (a b : ℝ) : IsOpen (Iv a b) :=
  (isOpen_Ioo (a := a) (b := b)).preimage continuous_subtype_val

theorem Iv_subset_Lsrc {a b : ℝ} (hb : b ≤ 1) : Iv a b ⊆ RefIcc.Lsrc := by
  intro p hp
  rw [RefIcc.Lsrc, SteklovLean.chart_bot]
  exact lt_of_lt_of_le hp.2 hb

theorem strip_subset_image {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    {v : E1 | a < v 0 ∧ v 0 < b} ⊆ extChartAt (𝓡∂ 1) (⊥ : MI) '' Iv a b := by
  rintro v ⟨hv0, hv1⟩
  refine ⟨⟨v 0, ⟨le_trans ha hv0.le, le_trans hv1.le hb⟩⟩, ⟨hv0, hv1⟩, ?_⟩
  rw [RefIcc.extL (⊥ : MI) (by norm_num) _]
  ext i
  have : i = 0 := Subsingleton.elim i 0
  subst this
  rfl

theorem volume_strip (a b : ℝ) :
    volume {v : E1 | a < v 0 ∧ v 0 < b} = ENNReal.ofReal (b - a) := by
  have hc : Continuous fun v : E1 ↦ v 0 :=
    @PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0
  have hmeas : MeasurableSet {v : E1 | a < v 0 ∧ v 0 < b} :=
    ((isOpen_Ioo (a := a) (b := b)).preimage hc).measurableSet
  have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → E1) ⁻¹' {v : E1 | a < v 0 ∧ v 0 < b}
      = Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo a b) := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩ i _
      have : i = 0 := Subsingleton.elim i 0
      subst this
      exact ⟨h1, h2⟩
    · intro h
      have h0 := h 0 (Set.mem_univ _)
      exact ⟨h0.1, h0.2⟩
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet, hpre,
    volume_pi_pi]
  simp [Real.volume_Ioo]

/-- **A lower bound on the Riemannian measure of a coordinate interval.** -/
theorem νIcc_Iv_ge {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ENNReal.ofReal (b - a) ≤ νIcc (Iv a b) := by
  rw [νIcc_of_subset (Iv a b) (isOpen_Iv a b).measurableSet (Iv_subset_Lsrc hb),
    ← volume_strip a b]
  exact measure_mono (strip_subset_image ha hb)

/-! ### 6.4  A divergent weighted integral. -/

/-- A weight that is positive everywhere and vanishes to first order at the left endpoint. -/
def rhoPos : MI → ℝ := fun p ↦ if (p : ℝ) ≤ 0 then 1 else (p : ℝ)

theorem rhoPos_pos (p : MI) : 0 < rhoPos p := by
  unfold rhoPos
  split
  · norm_num
  · rename_i h; exact lt_of_not_ge h

theorem rhoPos_eq {p : MI} (h : 0 < (p : ℝ)) : rhoPos p = (p : ℝ) := by
  simp [rhoPos, not_le.2 h]

theorem measurable_rhoPos : Measurable rhoPos :=
  Measurable.ite ((isClosed_Iic.preimage continuous_subtype_val).measurableSet)
    measurable_const continuous_subtype_val.measurable

/-- **The key divergence.**  `∫ ρ^{-2} dV = ∞` for this positive weight. -/
theorem lintegral_rhoPos_neg_two : ∫⁻ x, wt rhoPos (-2 : ℝ) x ∂νIcc = ⊤ := by
  have key : ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (n : ℝ) ≤ ∫⁻ x, wt rhoPos (-2 : ℝ) x ∂νIcc := by
    intro n hn
    set t : ℝ := 1/(n : ℝ) with ht
    have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have ht0 : 0 < t := by rw [ht]; positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hn0]; exact_mod_cast hn
    -- on `Iv 0 t` the weight is at least `t^(-2)`
    have hlow : ∀ x ∈ Iv 0 t, ENNReal.ofReal (t ^ (-2 : ℝ)) ≤ wt rhoPos (-2 : ℝ) x := by
      intro x hx
      rw [wt_eq_ofReal_rpow (rhoPos_pos x), rhoPos_eq hx.1]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hx.1 hx.2.le (by norm_num))
    have h1 : ENNReal.ofReal (t ^ (-2 : ℝ)) * νIcc (Iv 0 t)
        ≤ ∫⁻ x in Iv 0 t, wt rhoPos (-2 : ℝ) x ∂νIcc := by
      rw [← setLIntegral_const (Iv 0 t) (ENNReal.ofReal (t ^ (-2 : ℝ)))]
      exact setLIntegral_mono_ae (measurable_wt measurable_rhoPos _).aemeasurable
        (Filter.Eventually.of_forall hlow)
    have h2 : ∫⁻ x in Iv 0 t, wt rhoPos (-2 : ℝ) x ∂νIcc ≤ ∫⁻ x, wt rhoPos (-2 : ℝ) x ∂νIcc :=
      setLIntegral_le_lintegral _ _
    have h3 : ENNReal.ofReal (t ^ (-2 : ℝ)) * ENNReal.ofReal t
        ≤ ENNReal.ofReal (t ^ (-2 : ℝ)) * νIcc (Iv 0 t) := by
      refine mul_le_mul' (le_refl _) ?_
      have := νIcc_Iv_ge (a := 0) (b := t) le_rfl ht1
      simpa using this
    have harith : ENNReal.ofReal (t ^ (-2 : ℝ)) * ENNReal.ofReal t = ENNReal.ofReal (n : ℝ) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      congr 1
      have : t ^ (-2 : ℝ) * t = t ^ (-1 : ℝ) := by
        nth_rewrite 2 [show t = t ^ (1 : ℝ) by rw [Real.rpow_one]]
        rw [← Real.rpow_add ht0]
        norm_num
      rw [this, Real.rpow_neg_one, ht, one_div, inv_inv]
    rw [← harith]
    exact le_trans h3 (le_trans h1 h2)
  by_contra hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (∫⁻ x, wt rhoPos (-2 : ℝ) x ∂νIcc).toReal
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have := key (n + 1) hn1
  rw [ENNReal.ofReal_le_iff_le_toReal hcon] at this
  have hcast : ((n : ℝ)) < ((n : ℝ) + 1) := by linarith
  push_cast at this
  linarith



/-! ### 6.5  The space is not everything: an explicit function OUTSIDE it (with `ρ ≡ 1`). -/

/-- `g = 1/ρ`, i.e. `1/x` near the left endpoint: in no `W^{0,2}_δ` with `ρ ≡ 1`. -/
def gBlow : MI → ℝ := fun p ↦ 1 / rhoPos p

theorem measurable_gBlow : Measurable gBlow := measurable_const.div measurable_rhoPos

theorem pointwise_gBlow (x : MI) (s : ℝ) :
    ‖gBlow x‖ₑ ^ (2:ℝ) * wt (fun _ : MI ↦ (1:ℝ)) s x = wt rhoPos (-2 : ℝ) x := by
  have hr : 0 < rhoPos x := rhoPos_pos x
  have h1 : gBlow x = rhoPos x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, gBlow, one_div]
  simp only [wt_one, mul_one]
  rw [h1, Real.enorm_eq_ofReal (Real.rpow_nonneg hr.le _),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), wt_eq_ofReal_rpow hr]
  congr 1
  rw [← Real.rpow_mul hr.le]
  norm_num

/-- **`W^{0,2}_δ` is a proper subspace**: `1/x` is in none of them (`ρ ≡ 1`, any `δ`). -/
theorem not_memW02_gBlow (δ : ℝ) :
    ¬ MemW02 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ gBlow := by
  intro h
  have hsq := eLpNorm_two_sq (α := MI) νIcc measurable_gBlow
    (measurable_wt (rho := fun _ : MI ↦ (1:ℝ)) measurable_const (2 * δ))
  have hint : ∫⁻ x, ‖gBlow x‖ₑ ^ (2:ℝ) * wt (fun _ : MI ↦ (1:ℝ)) (2 * δ) x ∂νIcc = ⊤ := by
    rw [lintegral_congr fun x ↦ pointwise_gBlow x (2 * δ)]
    exact lintegral_rhoPos_neg_two
  rw [hint] at hsq
  rcases ENNReal.rpow_eq_top_iff.mp hsq with ⟨_, hneg⟩ | ⟨htop', _⟩
  · norm_num at hneg
  · exact absurd htop' h.eLpNorm_ne_top

theorem not_memW12Pointwise_gBlow (δ : ℝ) :
    ¬ MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ gBlow :=
  fun h ↦ not_memW02_gBlow δ h.1

/-! ### 6.6  `δ` genuinely moves the space, for a strictly positive weight. -/

theorem memW12Pointwise_rhoPos_zero :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos 0 (fun _ ↦ (1:ℝ)) := by
  constructor
  · show MemLp (fun _ : MI ↦ (1:ℝ)) 2 (νIcc.withDensity (wt rhoPos (2 * 0)))
    have hw : wt rhoPos (2 * (0:ℝ)) = fun _ : MI ↦ (1:ℝ≥0∞) := by
      funext x; simp [wt_apply]
    have h2 : (νIcc.withDensity fun _ : MI ↦ (1:ℝ≥0∞)) = νIcc := withDensity_one
    rw [hw, h2]
    exact memLp_const _
  · rw [dfNorm_const]
    exact MemLp.zero'

theorem not_memW12Pointwise_rhoPos_neg_one :
    ¬ MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos (-1) (fun _ ↦ (1:ℝ)) := by
  intro h
  have h1 : MemLp (fun _ : MI ↦ (1:ℝ)) 2 (νIcc.withDensity (wt rhoPos (2 * (-1)))) := h.1
  have hsq := eLpNorm_two_sq (α := MI) νIcc (f := fun _ : MI ↦ (1:ℝ)) measurable_const
    (measurable_wt measurable_rhoPos (2 * (-1 : ℝ)))
  have hint : ∫⁻ x, ‖(1:ℝ)‖ₑ ^ (2:ℝ) * wt rhoPos (2 * (-1 : ℝ)) x ∂νIcc = ⊤ := by
    have he : (2 : ℝ) * (-1) = -2 := by norm_num
    rw [he]
    simpa using lintegral_rhoPos_neg_two
  rw [hint] at hsq
  rcases ENNReal.rpow_eq_top_iff.mp hsq with ⟨_, hneg⟩ | ⟨htop', _⟩
  · norm_num at hneg
  · exact absurd htop' h1.eLpNorm_ne_top

/-- **`δ` is not inert.**  Same manifold, same strictly positive weight, same function: in the
space at `δ = 0`, out of it at `δ = -1`. -/
theorem delta_matters :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos 0 (fun _ ↦ (1:ℝ)) ∧
      ¬ MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos (-1) (fun _ ↦ (1:ℝ)) :=
  ⟨memW12Pointwise_rhoPos_zero, not_memW12Pointwise_rhoPos_neg_one⟩

/-- **But the claimed witness cannot see any of this**: with `ρ ≡ 1` the weighted measure is the
same measure at every `δ`, so `Icc.memW12Pointwise_one` says nothing about `δ`. -/
theorem delta_inert_for_rho_one (δ δ' : ℝ) (f : MI → ℝ) :
    MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ f ↔
      MemW12Pointwise (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ' f := by
  unfold MemW12Pointwise MemW02
  rw [withDensity_wt_one, withDensity_wt_one, withDensity_wt_one, withDensity_wt_one]

end Refute

end Icc

end SteklovLean.Pointwise

end

section RefuterAxioms
/-- info: 'SteklovLean.Pointwise.Icc.memW12Pointwise_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.memW12Pointwise_unfold
/-- info: 'SteklovLean.Pointwise.Icc.gradient_term_is_W02_at_delta_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.gradient_term_is_W02_at_delta_add_one
/-- info: 'SteklovLean.Pointwise.Icc.dfNorm_zero_of_not_mdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.dfNorm_zero_of_not_mdiff
/-- info: 'SteklovLean.Pointwise.Icc.dfNorm_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.dfNorm_step
/-- info: 'SteklovLean.Pointwise.Icc.memW12Pointwise_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.memW12Pointwise_step
/-- info: 'SteklovLean.Pointwise.Icc.νIcc_Iv_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.νIcc_Iv_ge
/-- info: 'SteklovLean.Pointwise.Icc.volume_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.volume_strip
/-- info: 'SteklovLean.Pointwise.Icc.lintegral_rhoPos_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.lintegral_rhoPos_neg_two
/-- info: 'SteklovLean.Pointwise.Icc.not_memW12Pointwise_gBlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.not_memW12Pointwise_gBlow
/-- info: 'SteklovLean.Pointwise.Icc.memW12Pointwise_rhoPos_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.memW12Pointwise_rhoPos_zero
/-- info: 'SteklovLean.Pointwise.Icc.not_memW12Pointwise_rhoPos_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.not_memW12Pointwise_rhoPos_neg_one
/-- info: 'SteklovLean.Pointwise.Icc.delta_matters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.delta_matters
/-- info: 'SteklovLean.Pointwise.Icc.delta_inert_for_rho_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Pointwise.Icc.delta_inert_for_rho_one
end RefuterAxioms
