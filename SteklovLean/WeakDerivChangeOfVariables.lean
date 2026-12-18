module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.WeakDeriv
public import SteklovLean.CollarChartWeakDerivChangeOfVars
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Weak-derivative change of variables: forward direction and compact-support local-to-global

**Scope and limitations.**  This module provides two abstract lemmas for the bridge between
local and global weak-derivative data in the collar chart.  Neither lemma discharges `hApprox`
or `hBound` for the concrete carrier elements of rows 2/3; those require the additional
identifications:
1. `Measure.map b2.equivFunL μ2 = volume` — not provable from the Classical.choice
   construction of `b2`.
2. `Continuous (sqChartValue u)` — false (indicator-based function, not continuous).

**What this module proves.**

1. **Lemma A** (`HasWeakLineDerivAt.comp_continuousLinearEquiv`): the FORWARD direction of
   change-of-variables for weak line derivatives.  Given `L : E ≃L[ℝ] F` with
   `Measure.map L μ = ν` and `HasWeakLineDerivAt μ f g v`, we get
   `HasWeakLineDerivAt ν (f ∘ L.symm) (g ∘ L.symm) (L v)`.

   This complements the already-proved backward direction
   `HasWeakLineDerivAt.comp_measurePreserving_CLE` in `CollarChartWeakDerivChangeOfVars`.

2. **Lemma B** (`HasWeakLineDerivAtOn.toGlobal_of_compact_supp`): a local-to-global extension
   when BOTH `tsupport f` and `tsupport g` are compact subsets of the open domain `U`.
   The proof constructs a smooth cutoff via the manifold Urysohn lemma
   (`exists_contMDiffMap_one_nhds_of_subset_interior`) applied to the intermediate open set
   guaranteed by normality of `E`, then feeds it to the existing
   `HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff`.

   The instance `[SigmaCompactSpace E]` is required by the Urysohn lemma; for a
   finite-dimensional normed space over ℝ it is automatically inferred via
   `sigmaCompactSpace_of_locallyCompact_secondCountable` (which combines
   `ProperSpace` → `LocallyCompactSpace` from `FiniteDimensional` and
   `SeparableSpace` → `SecondCountableTopology` from separability of ℝ^n).

Both lemmas use only `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff Manifold

noncomputable section
set_option maxHeartbeats 800000

namespace SteklovLean.WeakDerivChangeOfVariables

open SteklovLean.WeakDeriv SteklovLean.CollarChartWeakDerivChangeOfVars

/-! ## Lemma A: forward CLE change of variables -/

set_option maxHeartbeats 400000 in
/-- **Lemma A (forward direction).** If `L : E ≃L[ℝ] F` pushes `μ` to `ν` and
`HasWeakLineDerivAt μ f g v`, then `HasWeakLineDerivAt ν (f ∘ L.symm) (g ∘ L.symm) (L v)`.

**Proof.** For any test `φ : F → ℝ`, the pullback `φ ∘ L` is smooth and compactly supported.
The chain rule gives `fderiv(φ ∘ L)(x)(v) = fderiv φ (L x) (L v)`, so the LHS
`∫ (f ∘ L.symm) * fderiv φ (L v) ∂ν` equals `∫ f * fderiv(φ ∘ L)(v) ∂μ` via
`MeasurableEmbedding.integral_map`.  Applying `H` and changing variables back on the RHS
yields the result.

**Relation to existing code.** This is the FORWARD direction of the CLE change-of-variables.
The backward direction (pullback from ν to μ via a measure-preserving T) is
`HasWeakLineDerivAt.comp_measurePreserving_CLE` in `CollarChartWeakDerivChangeOfVars`.

**Limitation.** The hypothesis `Measure.map L μ = ν` is an explicit parameter.  For
`L = b2.equivFunL : E → CoordinatePlane`, this requires `Measure.map b2.equivFunL μ2 = volume`,
which cannot be proved from the Classical.choice construction of `b2`. -/
theorem HasWeakLineDerivAt.comp_continuousLinearEquiv
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {ν : Measure F}
    (L : E ≃L[ℝ] F) (hL : Measure.map L μ = ν)
    {f g : E → ℝ} {v : E}
    (H : HasWeakLineDerivAt μ f g v) :
    HasWeakLineDerivAt ν (f ∘ L.symm) (g ∘ L.symm) (L v) := by
  intro φ hφ hφc
  have hME : MeasurableEmbedding (L : E → F) := L.toHomeomorph.measurableEmbedding
  -- Pullback test φ ∘ L is smooth and compactly supported
  have hφL_cd : ContDiff ℝ ∞ (φ ∘ L) := hφ.comp L.contDiff
  have hφL_cs : HasCompactSupport (φ ∘ L) :=
    hφc.comp_isClosedEmbedding L.toHomeomorph.isClosedEmbedding
  -- Chain rule: fderiv(φ ∘ L)(x)(v) = fderiv φ (L x) (L v)
  have hchain : ∀ x : E, fderiv ℝ (φ ∘ L) x v = fderiv ℝ φ (L x) (L v) := fun x => by
    rw [fderiv_comp x (hφ.differentiable (by simp) (L x)) L.differentiableAt,
        ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
    simp [ContinuousLinearEquiv.coe_coe]
  -- LHS: ∫ (f ∘ L.symm) * fderiv φ (L v) ∂ν = ∫ f * fderiv(φ∘L) v ∂μ
  have hLHS : ∫ y, (f ∘ L.symm) y * fderiv ℝ φ y (L v) ∂ν =
      ∫ x, f x * fderiv ℝ (φ ∘ L) x v ∂μ := by
    rw [← hL, hME.integral_map]
    simp_rw [comp, L.symm_apply_apply, ← hchain]
  -- RHS: ∫ (g ∘ L.symm) * φ ∂ν = ∫ g * (φ∘L) ∂μ
  have hRHS : ∫ y, (g ∘ L.symm) y * φ y ∂ν =
      ∫ x, g x * (φ ∘ L) x ∂μ := by
    rw [← hL, hME.integral_map]
    simp_rw [comp, L.symm_apply_apply]
  rw [hLHS, H (φ ∘ L) hφL_cd hφL_cs, hRHS]

/-! ## Lemma B: local-to-global with compact support in open domain -/

set_option maxHeartbeats 800000 in
/-- **Lemma B (local-to-global with compact support).** A local weak line derivative on `U`
extends to a global weak derivative provided both `tsupport f` and `tsupport g` are compact
subsets of `U`.

**Proof.** Let `K = tsupport f ∪ tsupport g` (compact, hence closed).  By normality of `E`
(`NormalSpace E` from `EMetric.instNormalSpace`) and `K ⊆ U`, there exists an open set `V`
with `K ⊆ V` and `closure V ⊆ U`.  The manifold Urysohn lemma
`exists_contMDiffMap_one_nhds_of_subset_interior` (applied to the model space `E` with
`I = 𝓘(ℝ, E)`, which is a smooth manifold via `instIsManifoldModelSpace`) produces
`χ : E → ℝ` with:
- `ContDiff ℝ ∞ χ` (via `ContMDiff.contDiff`),
- `tsupport χ ⊆ closure V ⊆ U` (from `∀ x ∉ V, χ x = 0`),
- `∀ x ∈ K, χ =ᶠ[𝓝 x] 1` (from `∀ᶠ x in 𝓝ˢ K, χ x = 1` via `eventually_nhdsSet_iff_forall`).
The conclusion follows from `HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff`.

**Why `tsupport g ⊆ U` is necessary.** If only `tsupport f ⊆ U` is known, the global IBP
fails because the RHS integral `∫ g * ψ` may receive contributions from outside `U` that the
local identity does not control.

**Instance note.** `[SigmaCompactSpace E]` is needed by `exists_contMDiffMap_one_nhds_of_subset_interior`.
For finite-dimensional normed spaces over ℝ, it follows from:
`LocallyCompactSpace` (via `ProperSpace` from `FiniteDimensional`) +
`SecondCountableTopology` (from `SeparableSpace` via separability of ℝ^n). -/
theorem HasWeakLineDerivAtOn.toGlobal_of_compact_supp
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} {v : E} {U : Set E}
    (hU : IsOpen U)
    (hf_sub : tsupport f ⊆ U)
    (hg_sub : tsupport g ⊆ U)
    (_hK : IsCompact (tsupport f ∪ tsupport g))
    (hH : HasWeakLineDerivAtOn μ f g v U) :
    HasWeakLineDerivAt μ f g v := by
  -- K = tsupport f ∪ tsupport g is compact and closed
  have hK_closed : IsClosed (tsupport f ∪ tsupport g) :=
    (isClosed_tsupport f).union (isClosed_tsupport g)
  have hK_sub : tsupport f ∪ tsupport g ⊆ U := Set.union_subset hf_sub hg_sub
  -- By normality, find open V with K ⊆ V and closure V ⊆ U
  obtain ⟨V, hV_open, hKV, hclV_sub⟩ :=
    normal_exists_closure_subset hK_closed hU hK_sub
  -- Manifold Urysohn: smooth cutoff χ that is 1 near K and 0 outside V
  -- E is a smooth manifold via modelWithCornersSelf ℝ E (instIsManifoldModelSpace)
  obtain ⟨χ_map, hχ_nhds, hχ_zero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, E)) (n := ⊤)
      hK_closed (by rwa [hV_open.interior_eq])
  -- Extract the underlying smooth function χ
  let χ : E → ℝ := χ_map
  -- ContDiff ℝ ∞ χ via ContMDiff ↔ ContDiff for model spaces
  have hχ_cd : ContDiff ℝ ∞ χ :=
    χ_map.contMDiff.contDiff
  -- tsupport χ ⊆ U: support χ ⊆ V (from hχ_zero), so closure(support χ) ⊆ closure V ⊆ U
  have hχ_supp : tsupport χ ⊆ U := by
    apply (closure_mono _).trans hclV_sub
    intro x hx
    by_contra hxV
    exact (Function.mem_support.mp hx) (hχ_zero x hxV)
  -- χ =ᶠ[𝓝 x] 1 for all x ∈ tsupport f ∪ tsupport g
  have hχ_nhds_K : ∀ x ∈ tsupport f ∪ tsupport g, χ =ᶠ[𝓝 x] 1 := by
    intro x hx
    exact eventually_nhdsSet_iff_forall.mp hχ_nhds x hx
  -- Apply the cutoff-based local-to-global lemma
  exact HasWeakLineDerivAtOn.toGlobal_of_nhds_cutoff hH hχ_cd hχ_supp hχ_nhds_K

end SteklovLean.WeakDerivChangeOfVariables

section AxiomCheck

open SteklovLean.WeakDerivChangeOfVariables

/-- info: 'SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv

/-- info: 'SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp

end AxiomCheck
