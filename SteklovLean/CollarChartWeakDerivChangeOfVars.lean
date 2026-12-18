module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Change-of-variables bridge lemmas for weak line derivatives (rows 2/3)

**What this module does NOT do.**  It does not discharge `hApprox` for the carrier elements
of rows 2/3, does not build the half-space Sobolev trace theorem, and does not promote rows 2 or
3 from `reduction` to `proved`.  Three blockers remain open:

1. `MeasurePreserving (b2.equivFunL : E → CoordinatePlane) μ2 volume` — not provable abstractly
   from the Classical.choice construction of `b2`.
2. Sobolev trace theorem for non-smooth functions — absent from the codebase.
3. `sqChartValue u` (indicator-based) is not continuous, so `tendsto_traceMollifier` does not apply.

**What this module proves.**

Two abstract bridge lemmas that are the analytic core of the change-of-variables step:

1. **Bridge Lemma 2** (`HasWeakLineDerivAt.comp_measurePreserving_CLE`): if `T : E ≃L[ℝ] F` is
   measure-preserving from `μ` to `ν`, and `HasWeakLineDerivAt ν f g w`, then
   `HasWeakLineDerivAt μ (f ∘ T) (g ∘ T) (T.symm w)`.

2. **Bridge Lemma 1** (`HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff`): if
   `HasWeakLineDerivAtOn μ f g v U` and a smooth cutoff `χ` satisfies `tsupport χ ⊆ U` and
   `χ =ᶠ[𝓝 x] 1` for all `x ∈ tsupport f ∪ tsupport g`, then `HasWeakLineDerivAt μ f g v`.

Both lemmas use only `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff

noncomputable section
set_option maxHeartbeats 800000

namespace SteklovLean.CollarChartWeakDerivChangeOfVars

open SteklovLean.WeakDeriv

/-! ## Bridge Lemma 2: change of variables under a MeasurePreserving CLE -/

set_option maxHeartbeats 400000 in
/-- **Bridge Lemma 2.** A weak line derivative pulls back through a measure-preserving
continuous linear equivalence.  If `T : E ≃L[ℝ] F` pushes `μ` to `ν` and
`HasWeakLineDerivAt ν f g w`, then `HasWeakLineDerivAt μ (f ∘ T) (g ∘ T) (T.symm w)`.

**Proof.** For any test `ψ : E → ℝ`, the pullback `ψ ∘ T.symm : F → ℝ` is smooth and compactly
supported.  Applying the `ν`-weak identity to `ψ ∘ T.symm` in direction `w`, then using:
(a) the chain rule `fderiv(ψ ∘ T.symm)(T x) w = fderiv ψ x (T.symm w)`; and
(b) the integral change-of-variables `∫ g ∘ T ∂μ = ∫ g ∂ν` via `MeasurePreserving.integral_comp`;
yields the desired `μ`-weak identity at direction `T.symm w`. -/
theorem HasWeakLineDerivAt.comp_measurePreserving_CLE
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {ν : Measure F}
    (T : E ≃L[ℝ] F) (hT : MeasurePreserving T μ ν)
    {f g : F → ℝ} {w : F}
    (H : HasWeakLineDerivAt ν f g w) :
    HasWeakLineDerivAt μ (f ∘ T) (g ∘ T) (T.symm w) := by
  intro ψ hψ hψc
  -- The pullback test function φ := ψ ∘ T.symm : F → ℝ
  have hφ : ContDiff ℝ ∞ (ψ ∘ T.symm) :=
    hψ.comp T.symm.contDiff
  have hφc : HasCompactSupport (ψ ∘ T.symm) :=
    hψc.comp_isClosedEmbedding T.symm.toHomeomorph.isClosedEmbedding
  -- Apply the weak identity to the pullback test function in direction w
  have hH := H (ψ ∘ T.symm) hφ hφc
  -- Chain rule: fderiv(ψ ∘ T.symm)(T x) w = fderiv ψ x (T.symm w)
  have hchain : ∀ x : E,
      fderiv ℝ (ψ ∘ T.symm) (T x) w = fderiv ℝ ψ x (T.symm w) := fun x => by
    rw [fderiv_comp (T x) (hψ.differentiable (by simp) (T.symm (T x)))
        T.symm.differentiableAt, ContinuousLinearEquiv.fderiv, T.symm_apply_apply,
        ContinuousLinearMap.comp_apply]
    -- ↑T.symm w = T.symm w: coercion CLE → CLM preserves application
    simp [ContinuousLinearEquiv.coe_coe]
  -- MeasurableEmbedding of T for integral change-of-variables
  have hME : MeasurableEmbedding (T : E → F) := T.toHomeomorph.measurableEmbedding
  -- LHS: ∫ (f∘T) * fderiv ψ (T.symm w) ∂μ = ∫ f * fderiv(ψ∘T.symm)(w) ∂ν
  have hLHS : ∫ x, (f ∘ T) x * fderiv ℝ ψ x (T.symm w) ∂μ =
      ∫ y, f y * fderiv ℝ (ψ ∘ T.symm) y w ∂ν := by
    have key : ∀ x : E, (f ∘ T) x * fderiv ℝ ψ x (T.symm w) =
        f (T x) * fderiv ℝ (ψ ∘ T.symm) (T x) w :=
      fun x => by rw [comp_apply, ← hchain x]
    simp_rw [key]
    exact hT.integral_comp hME (fun y => f y * fderiv ℝ (ψ ∘ T.symm) y w)
  -- RHS: ∫ (g∘T) * ψ ∂μ = ∫ g * (ψ∘T.symm) ∂ν
  have hRHS : ∫ x, (g ∘ T) x * ψ x ∂μ =
      ∫ y, g y * (ψ ∘ T.symm) y ∂ν := by
    have key : ∀ x : E, (g ∘ T) x * ψ x = g (T x) * (ψ ∘ T.symm) (T x) :=
      fun x => by simp [comp_apply, T.symm_apply_apply]
    simp_rw [key]
    exact hT.integral_comp hME (fun y => g y * (ψ ∘ T.symm) y)
  rw [hLHS, hH, ← hRHS]

/-! ## Bridge Lemma 1: local-to-global under a smooth cutoff -/

/-- **Bridge Lemma 1.** A local weak line derivative on `U` extends to a global one when a smooth
cutoff `χ` is identically `1` in a neighborhood of `tsupport f ∪ tsupport g` with
`tsupport χ ⊆ U`.

**Proof.** For any global test `ψ`, the product `χ * ψ` has `tsupport ⊆ U`.  The local identity
applied to `χ * ψ` gives `∫ f * fderiv(χψ)(v) = -∫ g * (χψ)`.

Since `χ =ᶠ[𝓝 x] 1` for each `x ∈ tsupport f`, we have `χ x = 1` and `fderiv ℝ χ x = 0` on
`tsupport f`, so the product rule shows `f * fderiv(χψ)(v) = f * fderiv(ψ)(v)` pointwise.

Since `χ x = 1` on `tsupport g`, `g * (χψ) = g * ψ` pointwise.

**Remaining blocker.** Existence of `χ` for compact `K = tsupport f ∪ tsupport g ⊆ U` open uses
the manifold Urysohn lemma (`exists_contMDiffMap_one_nhds_of_subset_interior`), which needs
`[NormalSpace E]` and `[SigmaCompactSpace E]`.  These hold for finite-dimensional normed spaces
(from `ProperSpace`) but are not proved here. -/
theorem HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g χ : E → ℝ} {v : E} {U : Set E}
    (hH : HasWeakLineDerivAtOn μ f g v U)
    (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_sub : tsupport χ ⊆ U)
    (hχ_nhds : ∀ x ∈ tsupport f ∪ tsupport g, χ =ᶠ[𝓝 x] 1) :
    HasWeakLineDerivAt μ f g v := by
  intro ψ hψ hψc
  -- The localized test function χ * ψ lives inside U
  have hχψ_cd : ContDiff ℝ ∞ (χ * ψ) := hχ_cd.mul hψ
  have hχψ_cpt : HasCompactSupport (χ * ψ) := hψc.mul_left
  have hχψ_sub : tsupport (χ * ψ) ⊆ U := tsupport_mul_subset_left.trans hχ_sub
  -- Local identity with test χ * ψ
  have hlocal := hH (χ * ψ) hχψ_cd hχψ_cpt hχψ_sub
  -- On tsupport f: χ = 1 (from eventuallyEq) and fderiv χ = 0
  have hχx_f : ∀ x ∈ tsupport f, χ x = 1 :=
    fun x hx => (hχ_nhds x (mem_union_left _ hx)).eq_of_nhds
  have hfderiv_χ_f : ∀ x ∈ tsupport f, fderiv ℝ χ x v = 0 := fun x hx => by
    have heq : χ =ᶠ[𝓝 x] 1 := hχ_nhds x (mem_union_left _ hx)
    rw [heq.fderiv_eq]
    simp
  -- On tsupport g: χ = 1
  have hχx_g : ∀ x ∈ tsupport g, χ x = 1 :=
    fun x hx => (hχ_nhds x (mem_union_right _ hx)).eq_of_nhds
  -- Product rule: fderiv(χ * ψ)(x)(v) = χ x * fderiv ψ x v + fderiv χ x v * ψ x
  have hprod : ∀ x : E, fderiv ℝ (χ * ψ) x v =
      χ x * fderiv ℝ ψ x v + fderiv ℝ χ x v * ψ x := fun x => by
    have hmul := ((hχ_cd.differentiable (by simp) x).hasFDerivAt.mul
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (χ * ψ) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  -- Pointwise: f * fderiv(χψ)(v) = f * fderiv(ψ)(v)
  have hfderiv_eq : ∀ x, f x * fderiv ℝ (χ * ψ) x v = f x * fderiv ℝ ψ x v := fun x => by
    by_cases hx : x ∈ tsupport f
    · rw [hprod, hχx_f x hx, hfderiv_χ_f x hx]
      ring
    · have hf : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [hf]
  -- Pointwise: g * (χψ) = g * ψ
  have hg_eq : ∀ x, g x * (χ * ψ) x = g x * ψ x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ tsupport g
    · rw [hχx_g x hx, one_mul]
    · have hg : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [hg]
  -- Conclude
  calc ∫ x, f x * fderiv ℝ ψ x v ∂μ
      = ∫ x, f x * fderiv ℝ (χ * ψ) x v ∂μ :=
          (integral_congr_ae (.of_forall hfderiv_eq)).symm
    _ = -(∫ x, g x * (χ * ψ) x ∂μ) := hlocal
    _ = -(∫ x, g x * ψ x ∂μ) := by
          congr 1
          exact integral_congr_ae (.of_forall hg_eq)

end SteklovLean.CollarChartWeakDerivChangeOfVars

section AxiomCheck

open SteklovLean.CollarChartWeakDerivChangeOfVars

/-- info: 'SteklovLean.CollarChartWeakDerivChangeOfVars.HasWeakLineDerivAt.comp_measurePreserving_CLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CollarChartWeakDerivChangeOfVars.HasWeakLineDerivAt.comp_measurePreserving_CLE

/-- info: 'SteklovLean.CollarChartWeakDerivChangeOfVars.HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CollarChartWeakDerivChangeOfVars.HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff

end AxiomCheck
