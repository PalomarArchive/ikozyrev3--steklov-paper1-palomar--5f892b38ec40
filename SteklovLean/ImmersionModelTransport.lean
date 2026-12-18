module

public import SteklovLean.ImmersionCoordinates
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

/-!
# Transporting immersions across an equivalent manifold model

Changing the normed model of a manifold by a continuous linear equivalence
does not change whether a fixed map is an immersion.  Mathlib already proves
the corresponding invariance for `ContMDiff`; this file supplies the missing
immersion direction needed by the regular-end graph model.
-/

noncomputable section

set_option autoImplicit false

open Function Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionModelTransport

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {x : M}

/-- An immersion at a point remains an immersion after replacing the source
model by a continuously linearly equivalent model. -/
theorem isImmersionAtOfComplement_transContinuousLinearEquiv
    (e : E ≃L[𝕜] E') [IsManifold I n M] [IsManifold J n N]
    (h : IsImmersionAtOfComplement F I J n f x) :
    IsImmersionAtOfComplement F (I.transContinuousLinearEquiv e) J n f x := by
  let eprod : (E' × F) ≃L[𝕜] E × F :=
    e.symm.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)
  refine IsImmersionAtOfComplement.mk_of_charts
    (eprod.trans h.equiv) h.domChart h.codChart
    h.mem_domChart_source h.mem_codChart_source ?_ h.codChart_mem_maximalAtlas
    h.source_subset_preimage_source ?_
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    have hdom := h.domChart_mem_maximalAtlas
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hdom
    simpa using hdom
  · intro y hy
    have hy' : e.symm y ∈ (h.domChart.extend I).target := by
      simpa [ModelWithCorners.transContinuousLinearEquiv] using hy
    have hw := h.writtenInCharts hy'
    simpa [eprod, Function.comp_def, ModelWithCorners.transContinuousLinearEquiv,
      OpenPartialHomeomorph.extend] using hw

/-- The corresponding global transport with a fixed complement. -/
theorem isImmersionOfComplement_transContinuousLinearEquiv
    (e : E ≃L[𝕜] E') [IsManifold I n M] [IsManifold J n N]
    (h : IsImmersionOfComplement F I J n f) :
    IsImmersionOfComplement F (I.transContinuousLinearEquiv e) J n f :=
  fun x ↦ isImmersionAtOfComplement_transContinuousLinearEquiv e (h x)

/-- A global immersion remains one after an equivalent change of its source
model. -/
theorem isImmersion_transContinuousLinearEquiv
    (e : E ≃L[𝕜] E') [IsManifold I n M] [IsManifold J n N]
    (h : IsImmersion I J n f) :
    IsImmersion (I.transContinuousLinearEquiv e) J n f :=
  (isImmersionOfComplement_transContinuousLinearEquiv e
    h.isImmersionOfComplement_complement).isImmersion

/-- The differential in the original model is the differential in the
equivalent model composed with the differential of the identity change of
model.  This coordinate-free form avoids choosing a formula for the tangent
identification. -/
theorem mfderiv_eq_transContinuousLinearEquiv_comp
    (e : E ≃L[𝕜] E') [IsManifold I 1 M]
    (hf : MDifferentiableAt (I.transContinuousLinearEquiv e) J f x) :
    mfderiv I J f x =
      (mfderiv (I.transContinuousLinearEquiv e) J f x).comp
        (mfderiv I (I.transContinuousLinearEquiv e) id x) := by
  have hid : MDifferentiableAt I (I.transContinuousLinearEquiv e) id x :=
    ((ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e) :
      M ≃ₘ^1⟮I, I.transContinuousLinearEquiv e⟯ M).contMDiff.mdifferentiableAt
        (by norm_num)
  have hc := mfderiv_comp x hf hid
  rw [show (f ∘ id) = f by rfl] at hc
  exact hc

end SteklovLean.ImmersionModelTransport

namespace SteklovLean.ImmersionCoordinates.C2Immersion

open SteklovLean.ImmersionModelTransport

/-- Repackage a genuine `C²` immersion after an equivalent change of the
source model.  The underlying map is definitionally unchanged. -/
def transContinuousLinearEquiv
    {E₀ E₁ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₀] [TopologicalSpace M₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [ChartedSpace H₀ M₀]
    [IsManifold I₀ 2 M₀]
    (F₀ : C2Immersion (M := M₀) I₀) (e : E₀ ≃L[ℝ] E₁) :
    C2Immersion (M := M₀) (I₀.transContinuousLinearEquiv e) where
  toFun := F₀.toFun
  isImmersion := isImmersion_transContinuousLinearEquiv e F₀.isImmersion

@[simp]
theorem transContinuousLinearEquiv_toFun
    {E₀ E₁ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₀] [TopologicalSpace M₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [ChartedSpace H₀ M₀]
    [IsManifold I₀ 2 M₀]
    (F₀ : C2Immersion (M := M₀) I₀) (e : E₀ ≃L[ℝ] E₁) :
    (F₀.transContinuousLinearEquiv e).toFun = F₀.toFun :=
  rfl

end SteklovLean.ImmersionCoordinates.C2Immersion

section AxiomCheck

open SteklovLean.ImmersionModelTransport
open SteklovLean.ImmersionCoordinates

/-- info: 'SteklovLean.ImmersionModelTransport.isImmersionAtOfComplement_transContinuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isImmersionAtOfComplement_transContinuousLinearEquiv

/-- info: 'SteklovLean.ImmersionModelTransport.isImmersion_transContinuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isImmersion_transContinuousLinearEquiv

/-- info: 'SteklovLean.ImmersionModelTransport.mfderiv_eq_transContinuousLinearEquiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mfderiv_eq_transContinuousLinearEquiv_comp

/-- info: 'SteklovLean.ImmersionCoordinates.C2Immersion.transContinuousLinearEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms C2Immersion.transContinuousLinearEquiv

end AxiomCheck
