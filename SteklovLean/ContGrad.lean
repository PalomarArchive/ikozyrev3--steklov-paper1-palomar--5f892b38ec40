module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RiemannianGradient
public import SteklovLean.SobolevW12
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

/-!
# The carrier of `W^{1,2}` is exactly the `C¹` functions

`SteklovLean.SobolevW12` builds the weighted Sobolev space of a Riemannian manifold as the
completion of a carrier `C1d` of functions that are `C¹` **and carry a continuous gradient field**.
The second clause was there for a reason — measurability of `|df|_g` does not follow from `C¹`-ness
by anything Mathlib knows — but it left the carrier possibly *smaller* than the intended
`C¹ ∩ W^{1,2}_δ`, and that was recorded there as an open point of the construction, settled only
on the one-dimensional witness.

This file settles it on **any** manifold: a `C¹` function has a continuous gradient field, so the
extra clause is free and the carrier is the intended one.  The missing ingredient was that raising
an index preserves continuity, which is `SteklovLean.RiemannianGradient`; here it is fed the
components of `df` along the frame of a trivialization, whose continuity is Mathlib's
`ContMDiff.contMDiff_tangentMap`.

## Main results

* `grad` — the gradient of `f`, fibrewise the metric dual of `mvfderiv`.
* `hasContGrad_of_contMDiff` — **`C¹` implies `HasContGrad`**, on any Riemannian manifold.
* `norm_grad`, `continuous_dfNorm_of_contMDiff` — hence `|df|_g` is a **continuous** function on
  any Riemannian manifold, which is what makes the Sobolev norm well defined there.
* `mem_C1d_of_contMDiff` — and every smooth compactly supported function lies in the carrier, so
  the space is inhabited by something other than constants.
-/

open Bundle Set Module Filter MeasureTheory
open scoped Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.ContGrad

open SteklovLean.RiemannianGradient SteklovLean.MS SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## 1. The gradient -/

/-- **The gradient of `f` at `x`**: the metric dual of the differential.  Mathlib has no gradient
on a manifold, so this is built from the fibrewise Riesz isomorphism. -/
def grad (f : M → ℝ) (x : M) : TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I f x)

set_option linter.unusedSectionVars false in
theorem mvfderiv_eq_inner_grad (f : M → ℝ) (x : M) (w : TangentSpace I x) :
    mvfderiv I f x w = ⟪grad I f x, w⟫ := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm

set_option linter.unusedSectionVars false in
/-- In a tangent trivialization, the metric gradient is the frame combination obtained by solving
the Gram system for the components of `mvfderiv`.  This is a pointwise coordinate formula: it
does not assert smoothness of the coefficients, identify a chart second derivative, or make a
weak/global Sobolev claim. -/
theorem grad_eq_frame_sum_inverse_gramOp_mvfderiv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    (eb : Basis ι ℝ E) {f : M → ℝ} {x : M} (hx : x ∈ τ.baseSet) :
    grad I f x =
      ∑ i, (Ring.inverse (RiemannianGradient.gramOp τ eb x)
        (fun j ↦ mvfderiv I f x (RiemannianGradient.frame τ eb j x)) i) •
          RiemannianGradient.frame τ eb i x := by
  let c : ι → ℝ :=
    fun j ↦ mvfderiv I f x (RiemannianGradient.frame τ eb j x)
  let a : ι → ℝ := Ring.inverse (RiemannianGradient.gramOp τ eb x) c
  apply RiemannianGradient.eq_of_inner_frame_eq τ eb hx
  intro i
  rw [← mvfderiv_eq_inner_grad I f x (RiemannianGradient.frame τ eb i x)]
  rw [sum_inner]
  change c i = ∑ j, ⟪a j • RiemannianGradient.frame τ eb j x,
    RiemannianGradient.frame τ eb i x⟫
  have hterm : ∀ j, ⟪a j • RiemannianGradient.frame τ eb j x,
      RiemannianGradient.frame τ eb i x⟫ =
        RiemannianGradient.gram τ eb i j x * a j := by
    intro j
    rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
    ← RiemannianGradient.gramOp_apply τ eb x a i]
  have hsolve : RiemannianGradient.gramOp τ eb x a = c := by
    have h1 : ((RiemannianGradient.gramOp τ eb x) *
        Ring.inverse (RiemannianGradient.gramOp τ eb x)) c
        = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) c := by
      rw [Ring.mul_inverse_cancel _ (RiemannianGradient.isUnit_gramOp τ eb hx)]
    exact h1
  simpa only [a, c] using (congrFun hsolve i).symm

/-- The metric gradient of a constant scalar field vanishes. -/
theorem grad_const (c : ℝ) (x : M) : grad I (fun _ : M ↦ c) x = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [← mvfderiv_eq_inner_grad I (fun _ : M ↦ c) x w, mvfderiv_const]
  simp

/-- The metric gradient vanishes outside the topological support of its scalar field. -/
theorem grad_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    grad I f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ : M ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hmf : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
    rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hzero : mvfderiv I f x = 0 := by
    show (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap
        ∘L (mfderiv I 𝓘(ℝ, ℝ) f x) = 0
    rw [hmf]
    simp
  apply ext_inner_right ℝ
  intro w
  rw [← mvfderiv_eq_inner_grad I f x w, hzero]
  simp

/-- The metric gradient is locally zero outside the topological support of its scalar field. -/
theorem grad_eventuallyEq_zero_of_notMem_tsupport {f : M → ℝ} {x : M}
    (hx : x ∉ tsupport f) :
    grad I f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  exact grad_eq_zero_of_notMem_tsupport I hy


/-- Raising an index commutes with addition of differentiable scalar fields. -/
theorem grad_add {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (x : M) :
    grad I (f + g) x = grad I f x + grad I g x := by
  apply ext_inner_right ℝ
  intro w
  rw [← mvfderiv_eq_inner_grad I (f + g) x w, mvfderiv_add (hf x) (hg x)]
  change mvfderiv I f x w + mvfderiv I g x w = _
  rw [mvfderiv_eq_inner_grad I f x w, mvfderiv_eq_inner_grad I g x w, inner_add_left]

/-- Raising an index commutes with multiplication by a real constant. -/
theorem grad_smul (c : ℝ) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (x : M) :
    grad I (c • f) x = c • grad I f x := by
  apply ext_inner_right ℝ
  intro w
  have hcf : (c • f) = (fun _ : M ↦ c) • f := rfl
  rw [hcf, ← mvfderiv_eq_inner_grad I ((fun _ : M ↦ c) • f) x w,
    mvfderiv_smul mdifferentiableAt_const (hf x), mvfderiv_const]
  simp only [ContinuousLinearMap.zero_smulRight, add_zero, FunLike.coe_smul, Pi.smul_apply,
    mvfderiv_eq_inner_grad, smul_eq_mul, real_inner_smul_left]

/-- The regularity required to apply a second covariant derivative to the metric gradient. -/
def HasDiffGrad (f : M → ℝ) : Prop :=
  HasContGrad I f ∧ ∀ x, MDiffAt (T% (grad I f)) x

/-- The zero scalar field has differentiable metric gradient. -/
theorem HasDiffGrad.zero : HasDiffGrad I (0 : M → ℝ) := by
  refine ⟨HasContGrad.zero I, ?_⟩
  have hzero : grad I (0 : M → ℝ) = 0 := by
    funext y
    change grad I (fun _ : M ↦ 0) y = 0
    exact grad_const I 0 y
  intro x
  rw [hzero]
  exact mdifferentiableAt_zeroSection ..


/-- Differentiable-gradient regularity is preserved by addition. -/
theorem HasDiffGrad.add {f g : M → ℝ} (hf : HasDiffGrad I f) (hg : HasDiffGrad I g) :
    HasDiffGrad I (f + g) := by
  refine ⟨HasContGrad.add I hf.1 hg.1, ?_⟩
  have hgrad : grad I (f + g) = grad I f + grad I g := by
    funext y
    exact grad_add I hf.1.mdifferentiable hg.1.mdifferentiable y
  intro x
  rw [hgrad]
  exact mdifferentiableAt_add_section (hf.2 x) (hg.2 x)

/-- Differentiable-gradient regularity is preserved by real scalar multiplication. -/
theorem HasDiffGrad.const_smul (c : ℝ) {f : M → ℝ} (hf : HasDiffGrad I f) :
    HasDiffGrad I (c • f) := by
  refine ⟨HasContGrad.const_smul I c hf.1, ?_⟩
  have hgrad : grad I (c • f) = c • grad I f := by
    funext y
    exact grad_smul I c hf.1.mdifferentiable y
  intro x
  rw [hgrad]
  exact MDifferentiableAt.smul_const_section (hf.2 x)


/-! ## 2. `C¹` gives a continuous gradient field -/

/-- the second component of a tangent vector to `ℝ` is continuous: the tangent bundle of the model
space is the product -/
theorem continuous_tangentSnd :
    Continuous (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ (p.2 : ℝ)) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    (𝓘(ℝ, ℝ) : ModelWithCorners ℝ ℝ ℝ)).continuous

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- In a smooth local tangent frame, a coordinate of `df` loses exactly one derivative from the
scalar field.  This is the concrete right-hand-side regularity required by the local Gram solve:
the bundled tangent-map theorem supplies the derivative, the atlas frame is `C^n`, and the
second component of the target tangent bundle reads the resulting scalar. -/
theorem contMDiffAt_mvfderiv_frame
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) f)
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (eb : Basis ι ℝ E) {x : M} (hx : x ∈ τ.baseSet) (i : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)) x := by
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have htm : ContMDiff I.tangent (𝓘(ℝ, ℝ)).tangent n (tangentMap I 𝓘(ℝ, ℝ) f) :=
    hf.contMDiff_tangentMap le_rfl
  have hfr : ContMDiffAt I I.tangent n
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x :=
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hcomp := htm.contMDiffAt.comp x hfr
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := n)
  apply (hsnd.contMDiffAt.comp x hcomp).congr_of_eventuallyEq
  filter_upwards with y
  rfl

/-- **A `C¹` function on a Riemannian manifold has a continuous gradient field.**  This closes the
open point of `SteklovLean.SobolevW12`: the carrier of the Sobolev space is exactly the `C¹`
functions of finite norm, on any manifold and not only on the witness. -/
theorem hasContGrad_of_contMDiff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    HasContGrad I f := by
  refine ⟨hf.mdifferentiable one_ne_zero, grad I f, ?_, fun x w ↦ mvfderiv_eq_inner_grad I f x w⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  set τ := trivializationAt E (fun x : M ↦ TangentSpace I x) x₀ with hτ
  have hx₀ : x₀ ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set eb := Module.finBasis ℝ E with heb
  have htm : Continuous (tangentMap I 𝓘(ℝ, ℝ) f) :=
    ContMDiff.continuous_tangentMap hf le_rfl
  refine continuousAt_gradient τ eb (fun x w ↦ mvfderiv_eq_inner_grad I f x w) hx₀ (fun i ↦ ?_)
  have hfr : ContinuousOn
      (fun x ↦ (frame τ eb i x : TotalSpace E (fun x : M ↦ TangentSpace I x))) τ.baseSet :=
    continuousOn_frame τ eb i
  have hcomp : ContinuousOn (fun x ↦ mvfderiv I f x (frame τ eb i x)) τ.baseSet :=
    continuous_tangentSnd.comp_continuousOn (htm.comp_continuousOn hfr)
  exact hcomp.continuousAt (τ.open_baseSet.mem_nhds hx₀)

set_option linter.style.haveILetI false in
/-- A `C²` scalar field has a `C¹` metric-gradient section when the tangent Riemannian metric is
`C¹`.  Locally, `C²` gives `C¹` coordinates of `df` by the tangent-map theorem; the smooth atlas
Gram solve raises that covector, and the resulting coordinates are assembled in the same atlas
frame.  This is regularity of the smooth test core, not a `W^{2,2}` theorem. -/
theorem contMDiff_grad_of_contMDiff_two
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (grad I f)) := by
  intro x
  haveI : IsManifold I (1 + 1) M := by
    norm_num
    exact inferInstance
  let τ := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let eb := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set c : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y i ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 c x := by
    rw [contMDiffAt_pi_space]
    intro i
    simpa only [c] using contMDiffAt_mvfderiv_frame I (n := 1) hf τ eb hx i
  set a : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y ↦ Ring.inverse (RiemannianGradient.gramOp τ eb y) (c y)
  have ha : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 a x := by
    simpa only [a] using
      RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas τ eb I hx hc
  have hframe : ∀ i, ContMDiffAt I I.tangent 1
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x := fun i ↦
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hsum : ContMDiffAt I I.tangent 1
      (fun y ↦ ((∑ i, a y i • RiemannianGradient.frame τ eb i y : TangentSpace I y) :
        TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (contMDiffAt_pi_space.1 ha i).smul_section (hframe i)
  have hEq : ∀ y ∈ τ.baseSet,
      grad I f y = ∑ j, a y j • RiemannianGradient.frame τ eb j y := by
    intro y hy
    apply RiemannianGradient.eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← mvfderiv_eq_inner_grad I f y (RiemannianGradient.frame τ eb i y)]
    rw [sum_inner]
    have hterm : ∀ j, ⟪a y j • RiemannianGradient.frame τ eb j y,
        RiemannianGradient.frame τ eb i y⟫ =
        RiemannianGradient.gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
      ← RiemannianGradient.gramOp_apply τ eb y (a y) i]
    have hsolve : RiemannianGradient.gramOp τ eb y (a y) = c y := by
      have h1 : ((RiemannianGradient.gramOp τ eb y) *
          Ring.inverse (RiemannianGradient.gramOp τ eb y)) (c y)
          = (1 : (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (RiemannianGradient.isUnit_gramOp τ eb hy)]
      exact h1
    simpa only [c] using (congrFun hsolve i).symm
  have hgrad : ContMDiffAt I I.tangent 1
      (fun y ↦ (grad I f y : TangentBundle I M)) x := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (TotalSpace.mk' E y) (hEq y hy)
  exact hgrad

set_option linter.style.haveILetI false in
/- The preceding theorem is the first positive-order instance of the general regularity bridge.
   The order is kept explicit here so later Hessian consumers can use the exact regularity they
   have proved, while no Sobolev derivative is inferred. -/
theorem contMDiff_grad_of_contMDiff_succ
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) f) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% (grad I f)) := by
  intro x
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let τ := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let eb := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set c : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y i ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) n c x := by
    rw [contMDiffAt_pi_space]
    intro i
    simpa only [c] using contMDiffAt_mvfderiv_frame I (n := n) hf τ eb hx i
  set a : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y ↦ Ring.inverse (RiemannianGradient.gramOp τ eb y) (c y)
  have ha : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) n a x := by
    simpa only [a] using
      RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas τ eb I hx hc
  have hframe : ∀ i, ContMDiffAt I I.tangent n
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x := fun i ↦
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ ((∑ i, a y i • RiemannianGradient.frame τ eb i y : TangentSpace I y) :
        TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact ((contMDiffAt_pi_space.1 ha i).smul_section (hframe i))
  have hEq : ∀ y ∈ τ.baseSet,
      grad I f y = ∑ j, a y j • RiemannianGradient.frame τ eb j y := by
    intro y hy
    apply RiemannianGradient.eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← mvfderiv_eq_inner_grad I f y (RiemannianGradient.frame τ eb i y)]
    rw [sum_inner]
    have hterm : ∀ j, ⟪a y j • RiemannianGradient.frame τ eb j y,
        RiemannianGradient.frame τ eb i y⟫ =
        RiemannianGradient.gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
      ← RiemannianGradient.gramOp_apply τ eb y (a y) i]
    have hsolve : RiemannianGradient.gramOp τ eb y (a y) = c y := by
      have h1 : ((RiemannianGradient.gramOp τ eb y) *
          Ring.inverse (RiemannianGradient.gramOp τ eb y)) (c y)
          = (1 : (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (RiemannianGradient.isUnit_gramOp τ eb hy)]
      exact h1
    simpa only [c] using (congrFun hsolve i).symm
  have hgrad : ContMDiffAt I I.tangent n
      (fun y ↦ (grad I f y : TangentBundle I M)) x := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (TotalSpace.mk' E y) (hEq y hy)
  exact hgrad

set_option linter.style.haveILetI false in
/-- A `C²` scalar field has a differentiable metric gradient when the tangent Riemannian metric
is `C¹`.  This is the pointwise consequence of the stronger `C¹` gradient-section theorem above,
not a `W^{2,2}` theorem. -/
theorem hasDiffGrad_of_contMDiff_two
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    HasDiffGrad I f := by
  refine ⟨hasContGrad_of_contMDiff I (hf.of_le (by norm_num)), ?_⟩
  intro x
  exact (contMDiff_grad_of_contMDiff_two I hf x).mdifferentiableAt one_ne_zero

/-! ## 3. Consequences for the Sobolev norm -/

set_option linter.unusedSectionVars false in
/-- **`|∇f|_g` is `|df|_g`**: the Riesz map is an isometry, so the length of the gradient is the
dual norm of the differential — the quantity the Sobolev norm integrates. -/
theorem norm_grad (f : M → ℝ) (x : M) : ‖grad I f x‖ = dfNorm I f x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  show ‖(InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I f x)‖
      = ‖mvfderiv I f x‖
  exact LinearIsometryEquiv.norm_map _ _

/-- **`|df|_g` is continuous for a `C¹` function**, on any Riemannian manifold.  Before
`hasContGrad_of_contMDiff` this was out of reach: `dfNorm` is a fibrewise norm of a section of the
dual bundle, and nothing said that it varied continuously. -/
theorem continuous_dfNorm_of_contMDiff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    Continuous (dfNorm I f) := by
  obtain ⟨-, X, hXcont, hXrep⟩ := hasContGrad_of_contMDiff I hf
  have hinner : Continuous (fun x ↦ (⟪X x, X x⟫ : ℝ)) := Continuous.inner_bundle hXcont hXcont
  have heq : ∀ x, dfNorm I f x = √(⟪X x, X x⟫) := by
    intro x
    have h1 : ∀ w : TangentSpace I x, mvfderiv I f x w = ⟪X x, w⟫ := hXrep x
    have h2 : grad I f x = X x := by
      have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
      have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
      refine ext_inner_right ℝ (fun w ↦ ?_)
      rw [← mvfderiv_eq_inner_grad I f x w, h1 w]
    rw [← norm_grad I f x, h2, ← Real.sqrt_sq (norm_nonneg (X x)), real_inner_self_eq_norm_sq]
  rw [funext heq]
  exact Real.continuous_sqrt.comp hinner

set_option linter.unusedSectionVars false in
/-- **On a Riemannian manifold the carrier of `SobolevW12` is the `C¹` functions.**  One direction
is `hasContGrad_of_contMDiff`; the other is immediate, since a function with a continuous gradient
field is in particular `MDifferentiable`. -/
theorem mdifferentiable_of_hasContGrad {f : M → ℝ} (hf : HasContGrad I f) :
    MDifferentiable I 𝓘(ℝ, ℝ) f := hf.1

/-! ## 3b. The product rule

A partition-of-unity argument multiplies a Sobolev function by a smooth cutoff, so the carrier has
to be stable under that.  The product rule for the gradient — `∇(χf) = χ∇f + f∇χ` — carries the
continuity of the representing field, because `ContMDiff.smul_section` multiplies a continuous
section by a continuous scalar. -/

set_option linter.unusedSectionVars false in
/-- **The product rule for `HasContGrad`.** -/
theorem HasContGrad.mul {f g : M → ℝ} (hf : HasContGrad I f) (hg : HasContGrad I g) :
    HasContGrad I (fun x ↦ f x * g x) := by
  obtain ⟨hfd, X, hXc, hXr⟩ := hf
  obtain ⟨hgd, Y, hYc, hYr⟩ := hg
  have hfc : ContMDiff I 𝓘(ℝ, ℝ) 0 f := by
    rw [contMDiff_zero_iff]
    exact hfd.continuous
  have hgc : ContMDiff I 𝓘(ℝ, ℝ) 0 g := by
    rw [contMDiff_zero_iff]
    exact hgd.continuous
  have hmul : (fun x ↦ f x * g x) = f * g := rfl
  refine ⟨?_, fun x ↦ f x • Y x + g x • X x, ?_, ?_⟩
  · rw [hmul]
    exact fun x ↦ (hfd x).mul (hgd x)
  · rw [← contMDiff_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E))] at hXc hYc ⊢
    exact (hfc.smul_section hYc).add_section (hgc.smul_section hXc)
  · intro x w
    rw [hmul, mvfderiv_mul (hfd x) (hgd x)]
    simp only [add_apply, smul_apply, hXr x w, hYr x w, smul_eq_mul]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-! ## 4. The Sobolev space is inhabited

Before `hasContGrad_of_contMDiff` every inhabitant of the carrier had to be supplied by hand.  Now
the whole of `C_c^∞` is available on any manifold. -/

section Carrier

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ)

set_option linter.unusedSectionVars false in
/-- the differential vanishes off the support, so `|df|_g` has compact support too -/
theorem hasCompactSupport_dfNorm {f : M → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (dfNorm I f) := by
  have hsub : Function.support (dfNorm I f) ⊆ tsupport f := by
    intro x hx
    by_contra hcon
    refine hx ?_
    have hev : f =ᶠ[𝓝 x] (fun _ : M ↦ (0:ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hcon] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hmf : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    have hzero : mvfderiv I f x = 0 := by
      show (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap
          ∘L (mfderiv I 𝓘(ℝ, ℝ) f x) = 0
      rw [hmf]
      simp
    show ‖mvfderiv I f x‖ = 0
    rw [hzero]
    exact ContinuousLinearMap.opNorm_zero
  exact hfc.of_isClosed_subset isClosed_closure (closure_minimal hsub (isClosed_tsupport f))

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- **Every smooth compactly supported function is in the carrier of `W^{1,2}_δ`.**  The two
hypotheses say the weighted measures are finite on compacts, which is automatic for a locally
finite Riemannian measure and a locally bounded weight. -/
theorem mem_C1d_of_contMDiff
    [h0 : IsFiniteMeasureOnCompacts
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ)))]
    [h1 : IsFiniteMeasureOnCompacts
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfc : HasCompactSupport f) :
    f ∈ C1d I μ b rho δ := by
  refine ⟨hasContGrad_of_contMDiff I hf, ?_, ?_⟩
  · show MemLp f 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ)))
    exact hf.continuous.memLp_of_hasCompactSupport hfc
  · show MemLp (dfNorm I f) 2
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))
    exact (continuous_dfNorm_of_contMDiff I hf).memLp_of_hasCompactSupport
      (hasCompactSupport_dfNorm I hfc)

end Carrier

end SteklovLean.ContGrad

section AxiomCheck
/-- info: 'SteklovLean.ContGrad.mvfderiv_eq_inner_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.mvfderiv_eq_inner_grad

/-- info: 'SteklovLean.ContGrad.grad_eq_frame_sum_inverse_gramOp_mvfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_eq_frame_sum_inverse_gramOp_mvfderiv

/-- info: 'SteklovLean.ContGrad.hasContGrad_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.hasContGrad_of_contMDiff
/-- info: 'SteklovLean.ContGrad.contMDiffAt_mvfderiv_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.contMDiffAt_mvfderiv_frame
/-- info: 'SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two
/-- info: 'SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_succ
/-- info: 'SteklovLean.ContGrad.hasDiffGrad_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.hasDiffGrad_of_contMDiff_two
/-- info: 'SteklovLean.ContGrad.norm_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.norm_grad
/-- info: 'SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff
/-- info: 'SteklovLean.ContGrad.HasContGrad.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.HasContGrad.mul
/-- info: 'SteklovLean.ContGrad.mem_C1d_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.mem_C1d_of_contMDiff
/-- info: 'SteklovLean.ContGrad.grad_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_add
/-- info: 'SteklovLean.ContGrad.grad_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_smul

/-- info: 'SteklovLean.ContGrad.grad_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_const
/-- info: 'SteklovLean.ContGrad.grad_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_eq_zero_of_notMem_tsupport
/-- info: 'SteklovLean.ContGrad.grad_eventuallyEq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.grad_eventuallyEq_zero_of_notMem_tsupport
/-- info: 'SteklovLean.ContGrad.HasDiffGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.HasDiffGrad
/-- info: 'SteklovLean.ContGrad.HasDiffGrad.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.HasDiffGrad.zero
/-- info: 'SteklovLean.ContGrad.HasDiffGrad.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.HasDiffGrad.add
/-- info: 'SteklovLean.ContGrad.HasDiffGrad.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ContGrad.HasDiffGrad.const_smul

end AxiomCheck
