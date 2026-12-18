module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Topology.VectorBundle.FiniteDimensional

@[expose] public section

/-!
# The gradient of a covector field on a Riemannian bundle is continuous

This is the piece of infrastructure a Sobolev space on a manifold cannot do without.  `|df|_g` and
the gradient field are what `W^{1,2}` is built from, and both are meaningless until one knows that
raising an index — passing from `df` to `∇f` through the metric — preserves continuity.  Mathlib
has Riemannian bundles (`IsContinuousRiemannianBundle`) and it has the fibrewise Riesz
isomorphism, but nothing joining them: no statement that the fibrewise Riesz map varies
continuously with the base point.

The proof is the classical one, made explicit.  Over a trivialization the metric is a continuous
family of Gram matrices in a frame, raising an index is solving a linear system, and inverting a
matrix is continuous.  Nothing here is about manifolds; it is a statement about vector bundles.

## Main results

* `frame`, `gram` — the frame induced by a trivialization and its Gram matrix, both continuous.
* `isUnit_gramOp` — the Gram operator is invertible: a Gram matrix of a basis is nondegenerate.
* `continuousAt_gradient` — **if the components of a covector field along a continuous frame are
  continuous, its metric dual is a continuous section.**
* `tendsto_norm_of_tendsto_components` — pointwise: a covector whose components along the frame
  are small is small.  This is what turns "the components of `df` vanish" into "`|df|_g` vanishes",
  and it needs no uniformity in the base point, so no continuity.
-/

open Bundle Set Module Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace SteklovLean.RiemannianGradient

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## 1. The frame of a trivialization -/

/-- the frame of `E x` obtained by pushing a basis of the model fibre through a trivialization -/
def frame (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F) (i : ι) (x : B) :
    E x := τ.symmL ℝ x (eb i)

variable (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F)

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem continuousOn_frame (i : ι) :
    ContinuousOn (fun x ↦ (frame τ eb i x : TotalSpace F E)) τ.baseSet := by
  have hmap : MapsTo (fun x : B ↦ (x, eb i)) τ.baseSet (τ.baseSet ×ˢ (univ : Set F)) := by
    intro x hx
    exact ⟨hx, mem_univ _⟩
  have hcomp : ContinuousOn
      (fun x : B ↦ (TotalSpace.mk' F x (τ.symm x (eb i)))) τ.baseSet :=
    τ.continuousOn_symm.comp ((continuous_id.prodMk continuous_const).continuousOn) hmap
  refine hcomp.congr (fun x hx ↦ ?_)
  simp [frame, τ.symmL_apply hx]

/-- the frame really is a basis of the fibre -/
def frameBasis {x : B} (hx : x ∈ τ.baseSet) : Basis ι ℝ (E x) :=
  eb.map (τ.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem frameBasis_apply {x : B} (hx : x ∈ τ.baseSet) (i : ι) :
    frameBasis τ eb hx i = frame τ eb i x := by
  have h : ((τ.continuousLinearEquivAt ℝ x hx).symm : F → E x) = τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq hx
  show (τ.continuousLinearEquivAt ℝ x hx).symm (eb i) = τ.symmL ℝ x (eb i)
  rw [← h]

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- A continuous scalar coefficient times the actual local frame is a continuous section on the
base set.  The proof stays in the given trivialization, so no global section algebra is assumed. -/
theorem continuousOn_smul_frame {a : B → ℝ}
    (ha : ContinuousOn a τ.baseSet) (i : ι) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (a x • frame τ eb i x)) τ.baseSet := by
  have hmap : MapsTo (fun x : B ↦ (x, a x • eb i)) τ.baseSet
      (τ.baseSet ×ˢ (univ : Set F)) := by
    intro x hx
    exact ⟨hx, mem_univ _⟩
  have hcomp : ContinuousOn
      (fun x : B ↦ TotalSpace.mk' F x (τ.symm x (a x • eb i))) τ.baseSet :=
    τ.continuousOn_symm.comp (continuousOn_id.prodMk (ha.smul continuousOn_const)) hmap
  refine hcomp.congr (fun x hx ↦ ?_)
  change TotalSpace.mk' F x (a x • τ.symmL ℝ x (eb i)) =
    TotalSpace.mk' F x (τ.symm x (a x • eb i))
  rw [← τ.symmL_apply (R := ℝ) hx, map_smul]

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- A two-term continuous coordinate combination of the actual local frame is a continuous
section on the base set.  This is the exact local bundle operation used by Gram--Schmidt below. -/
theorem continuousOn_two_smul_frame {a b : B → ℝ}
    (ha : ContinuousOn a τ.baseSet) (hb : ContinuousOn b τ.baseSet) (i j : ι) :
    ContinuousOn
      (fun x ↦ TotalSpace.mk' F x (a x • frame τ eb i x + b x • frame τ eb j x))
      τ.baseSet := by
  have hmap : MapsTo (fun x : B ↦ (x, a x • eb i + b x • eb j)) τ.baseSet
      (τ.baseSet ×ˢ (univ : Set F)) := by
    intro x hx
    exact ⟨hx, mem_univ _⟩
  have hcomp : ContinuousOn
      (fun x : B ↦ TotalSpace.mk' F x (τ.symm x (a x • eb i + b x • eb j))) τ.baseSet :=
    τ.continuousOn_symm.comp
      (continuousOn_id.prodMk ((ha.smul continuousOn_const).add (hb.smul continuousOn_const))) hmap
  refine hcomp.congr (fun x hx ↦ ?_)
  change TotalSpace.mk' F x (a x • τ.symmL ℝ x (eb i) + b x • τ.symmL ℝ x (eb j)) =
    TotalSpace.mk' F x (τ.symm x (a x • eb i + b x • eb j))
  rw [← τ.symmL_apply (R := ℝ) hx, map_add, map_smul, map_smul]

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- No vector of the local frame vanishes on the base set. -/
theorem frame_ne_zero {x : B} (hx : x ∈ τ.baseSet) (i : ι) : frame τ eb i x ≠ 0 := by
  rw [← frameBasis_apply τ eb hx]
  exact (frameBasis τ eb hx).ne_zero i

omit [Fintype ι] [DecidableEq ι] in
/-- The reciprocal length of a local-frame vector is continuous wherever that frame is defined. -/
theorem continuousOn_inv_norm_frame [IsContinuousRiemannianBundle F E] (i : ι) :
    ContinuousOn (fun x ↦ ‖frame τ eb i x‖⁻¹) τ.baseSet := by
  have hnorm : ContinuousOn (fun x ↦ ‖frame τ eb i x‖) τ.baseSet := by
    have h := ContinuousOn.inner_bundle (continuousOn_frame τ eb i) (continuousOn_frame τ eb i)
    refine (Real.continuous_sqrt.comp_continuousOn h).congr (fun x _ ↦ ?_)
    show ‖frame τ eb i x‖ = √(inner ℝ (frame τ eb i x) (frame τ eb i x))
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact hnorm.inv₀ (fun _ hx ↦ norm_ne_zero_iff.mpr (frame_ne_zero τ eb hx i))

omit [Fintype ι] [DecidableEq ι] in
/-- The first normalization operation required for a local orthonormal frame is continuous on
the actual trivialization base set.  It does not yet assert continuity of the second,
orthogonalized Gram--Schmidt vector. -/
theorem continuousOn_normalized_frame [IsContinuousRiemannianBundle F E] (i : ι) :
    ContinuousOn
      (fun x ↦ TotalSpace.mk' F x (‖frame τ eb i x‖⁻¹ • frame τ eb i x)) τ.baseSet :=
  continuousOn_smul_frame τ eb (continuousOn_inv_norm_frame τ eb i) i

section GramSchmidtFin2

variable [FiniteDimensional ℝ F]

/-- The canonical pointwise Gram--Schmidt orthonormal basis of a two-frame supplied by a
trivialization.  It is defined only from the actual local frame and its fibre metric, with no
choice of an unrelated pointwise basis.  This definition is deliberately pointwise: continuity
of the resulting basis as the base point varies is a separate local-frame theorem. -/
noncomputable def gramSchmidtOrthonormalBasisFin2
    (eb : Basis (Fin 2) ℝ F) {x : B} (hx : x ∈ τ.baseSet) :
    OrthonormalBasis (Fin 2) ℝ (E x) := by
  letI : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  exact InnerProductSpace.gramSchmidtOrthonormalBasis
    (Module.finrank_eq_card_basis (frameBasis τ eb hx)) (fun i ↦ frame τ eb i x)

omit [VectorBundle ℝ F E] [FiniteDimensional ℝ F] in
/-- The actual two-frame is linearly independent in every fibre of its base set. -/
theorem frame_linearIndependentFin2 (eb : Basis (Fin 2) ℝ F) {x : B} (hx : x ∈ τ.baseSet) :
    LinearIndependent ℝ (fun i ↦ frame τ eb i x) := by
  have hEq : (fun i ↦ frame τ eb i x) = frameBasis τ eb hx := by
    funext i
    exact (frameBasis_apply τ eb hx i).symm
  rw [hEq]
  exact (frameBasis τ eb hx).linearIndependent

/-- The unnormalized second Gram--Schmidt vector, written in the actual local two-frame. -/
def orthogonalizedFrameFin2 (eb : Basis (Fin 2) ℝ F) (x : B) : E x :=
  frame τ eb 1 x -
    (inner ℝ (frame τ eb 0 x) (frame τ eb 1 x) / ‖frame τ eb 0 x‖ ^ 2) • frame τ eb 0 x

omit [VectorBundle ℝ F E] [FiniteDimensional ℝ F] in
/-- In dimension two, the displayed local projection is exactly the second unnormalized
Gram--Schmidt vector. -/
theorem gramSchmidt_one_eq_orthogonalizedFrameFin2 (eb : Basis (Fin 2) ℝ F) (x : B) :
    InnerProductSpace.gramSchmidt ℝ (fun i ↦ frame τ eb i x) 1 =
      orthogonalizedFrameFin2 τ eb x := by
  unfold orthogonalizedFrameFin2
  rw [InnerProductSpace.gramSchmidt_def]
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hzero : InnerProductSpace.gramSchmidt ℝ (fun i ↦ frame τ eb i x) 0 =
      frame τ eb 0 x := by
    change InnerProductSpace.gramSchmidt ℝ (fun i ↦ frame τ eb i x) (⊥ : Fin 2) =
      frame τ eb (⊥ : Fin 2) x
    exact InnerProductSpace.gramSchmidt_bot ℝ (fun i ↦ frame τ eb i x)
  rw [hIio]
  simp only [Finset.sum_singleton]
  rw [hzero]
  simp only [Submodule.starProjection_singleton]
  norm_num

set_option linter.style.haveILetI false in
/-- At a point of the base set, the constructed basis is exactly the normalized Gram--Schmidt
system of the local frame.  In particular no nonzero direction is filled by a choice witness. -/
theorem gramSchmidtOrthonormalBasisFin2_apply
    (eb : Basis (Fin 2) ℝ F) {x : B} (hx : x ∈ τ.baseSet) (i : Fin 2) :
    gramSchmidtOrthonormalBasisFin2 τ eb hx i =
      InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ frame τ eb j x) i := by
  letI : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  unfold gramSchmidtOrthonormalBasisFin2
  apply InnerProductSpace.gramSchmidtOrthonormalBasis_apply
  have hlin := frame_linearIndependentFin2 τ eb hx
  intro hzero
  rw [InnerProductSpace.gramSchmidtNormed] at hzero
  exact (InnerProductSpace.gramSchmidt_ne_zero i hlin)
    ((smul_eq_zero.mp hzero).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hlin))))

end GramSchmidtFin2

omit [Fintype ι] [DecidableEq ι] in
/-- On the base set, the frame used for the Gram calculation is exactly Mathlib's atlas local
frame.  The equality makes the existing smooth-local-frame API available without claiming that a
trivialization's junk values outside its base set carry geometric meaning. -/
theorem frame_eq_localFrame_of_mem [MemTrivializationAtlas τ] {x : B} (hx : x ∈ τ.baseSet)
    (i : ι) : frame τ eb i x = τ.localFrame eb i x := by
  rw [τ.localFrame_apply_of_mem_baseSet eb hx]
  change τ.symmL ℝ x (eb i) = (τ.linearEquivAt ℝ x hx).symm (eb i)
  rw [τ.linearEquivAt_symm_apply]
  exact τ.symmL_apply (R := ℝ) hx (eb i)

omit [Fintype ι] [DecidableEq ι] in
/-- An atlas local trivialization supplies `C^n` regularity for the Gram frame at every point of
its base set.  This is a local fact about the actual frame used in the Riesz construction, not a
global frame or a chart-overlap assertion. -/
theorem contMDiffAt_frame_of_mem
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B] {n : ℕ∞ω}
    [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ] {x : B}
    (hx : x ∈ τ.baseSet) (i : ι) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x := by
  have hlocal := contMDiffAt_localFrame_of_mem (I := IB) n τ eb i hx
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (frame_eq_localFrame_of_mem τ eb hy i)

/-- A vector-bundle section which is regular on an open neighbourhood has a globally regular
representative with the same germ at the chosen point.  The construction is the actual local
section multiplied by a smooth bump whose topological support stays inside the open set. -/
theorem exists_contMDiff_global_germ_of_contMDiffOn
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    [T2Space B] [IsManifold IB ∞ B] {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB]
    {u : Set B} (hu : IsOpen u) {s : Π y : B, E y}
    (hs : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (T% s) u) {x : B} (hx : x ∈ u) :
    ∃ s' : Π y : B, E y, ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% s') ∧
      ∀ᶠ y in nhds x, s y = s' y := by
  have huN : u ∈ nhds x := hu.mem_nhds hx
  rcases (SmoothBumpFunction.nhds_basis_support (I := IB) huN).mem_iff.mp huN with
    ⟨φ, hφsub, _⟩
  refine ⟨(φ : B → ℝ) • s, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport
      (((φ.contMDiff).of_le ENat.LEInfty.out).contMDiffOn) hu hφsub hs
  · filter_upwards [φ.eventuallyEq_one] with y hy
    change s y = φ y • s y
    have hy' : φ y = (1 : ℝ) := by simpa using hy
    rw [hy', one_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- The actual frame of an atlas trivialization has a globally regular representative with the
same germ at each point of its base set.  Values outside the base set remain irrelevant: the bump
support is contained in that base set before the local frame is multiplied. -/
theorem exists_contMDiff_global_germ_frame_of_mem
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    [T2Space B] [IsManifold IB ∞ B] {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB]
    [MemTrivializationAtlas τ] {x : B} (hx : x ∈ τ.baseSet) (i : ι) :
    ∃ s : Π y : B, E y, ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% s) ∧
      ∀ᶠ y in nhds x, frame τ eb i y = s y := by
  apply exists_contMDiff_global_germ_of_contMDiffOn IB τ.open_baseSet
    (s := fun y ↦ frame τ eb i y) _ hx
  refine (τ.contMDiffOn_localFrame_baseSet (n := n) eb i).congr ?_
  intro y hy
  exact congrArg (TotalSpace.mk' F y) (frame_eq_localFrame_of_mem τ eb hy i)

/-- the linear combination map of the basis, as a continuous linear map -/
def combo : (ι → ℝ) →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (eb.equivFun.symm : (ι → ℝ) →ₗ[ℝ] F)

omit [DecidableEq ι] in
theorem combo_apply (a : ι → ℝ) : combo eb a = ∑ j, a j • eb j := eb.equivFun_symm_apply a

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- a vector orthogonal to the whole frame is zero -/
theorem eq_zero_of_inner_frame_eq_zero {x : B} (hx : x ∈ τ.baseSet) {w : E x}
    (h : ∀ i, ⟪w, frame τ eb i x⟫ = 0) : w = 0 := by
  have hbasis := frameBasis τ eb hx
  have hspan : ∀ v : E x, ⟪w, v⟫ = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℝ (Set.range (fun i ↦ frame τ eb i x)) := by
      have hr : Set.range (fun i ↦ frame τ eb i x) = Set.range (frameBasis τ eb hx) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i)⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i).symm⟩
      rw [hr, (frameBasis τ eb hx).span_eq]
      trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.1 (hspan w)

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem eq_of_inner_frame_eq {x : B} (hx : x ∈ τ.baseSet) {u u' : E x}
    (h : ∀ i, ⟪u, frame τ eb i x⟫ = ⟪u', frame τ eb i x⟫) : u = u' := by
  have hsub : u - u' = 0 := by
    refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
    rw [inner_sub_left, h i, sub_self]
  exact sub_eq_zero.1 hsub

/-! ## 2. The Gram operator -/

variable [IsContinuousRiemannianBundle F E]

/-- the Gram matrix of the frame -/
def gram (i j : ι) (x : B) : ℝ := ⟪frame τ eb i x, frame τ eb j x⟫

omit [Fintype ι] [DecidableEq ι] in
theorem continuousOn_gram (i j : ι) : ContinuousOn (gram τ eb i j) τ.baseSet :=
  ContinuousOn.inner_bundle (continuousOn_frame τ eb i) (continuousOn_frame τ eb j)

omit [Fintype ι] [DecidableEq ι] [IsContinuousRiemannianBundle F E] in
/-- A Gram coefficient is `C^n` at a point as soon as the two frame sections are `C^n` there.
This uses the smooth Riemannian-metric hypothesis, but does not claim that an arbitrary continuous
trivialization frame is smooth; that separate local-frame premise is retained explicitly. -/
theorem contMDiffAt_gram_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B} (i j : ι)
    (hi : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x)
    (hj : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb j y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, ℝ) n (gram τ eb i j) x := by
  change ContMDiffAt IB 𝓘(ℝ, ℝ) n
    (fun y ↦ ⟪frame τ eb i y, frame τ eb j y⟫) x
  exact hi.inner_bundle hj

/-- the Gram matrix, as an operator on coordinate space -/
def gramOp (x : B) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑ i, ∑ j, (gram τ eb i j x) •
    ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i).comp (ContinuousLinearMap.proj j))

omit [IsContinuousRiemannianBundle F E] in
/-- The coordinate Gram operator is `C^n` at a point when its frame sections are `C^n` there.
This is the smooth-metric half of the local Riesz calculation: it remains conditional on the
chosen frame's bundle regularity and does not assert a globally smooth trivialization. -/
theorem contMDiffAt_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B}
    (hframe : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x := by
  unfold gramOp
  apply ContMDiffAt.sum
  intro i _
  apply ContMDiffAt.sum
  intro j _
  exact (contMDiffAt_gram_of_contMDiff_frame τ eb IB i j (hframe i) (hframe j)).smul
    contMDiffAt_const

omit [IsContinuousRiemannianBundle F E] in
/-- For an atlas trivialization, the local Gram operator is `C^n` without a separately supplied
frame-smoothness premise.  It uses precisely the standard smooth local frame of a
`ContMDiffVectorBundle`; this remains a pointwise chart statement. -/
theorem contMDiffAt_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x :=
  contMDiffAt_gramOp_of_contMDiff_frame τ eb IB
    (fun i ↦ contMDiffAt_frame_of_mem τ eb IB hx i)

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
theorem gramOp_apply (x : B) (a : ι → ℝ) (k : ι) :
    gramOp τ eb x a k = ∑ j, gram τ eb k j x * a j := by
  simp only [gramOp, sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Pi.single_apply]

theorem continuousOn_gramOp : ContinuousOn (gramOp τ eb) τ.baseSet := by
  refine continuousOn_finsetSum _ (fun i _ ↦ continuousOn_finsetSum _ (fun j _ ↦ ?_))
  exact (continuousOn_gram τ eb i j).smul continuousOn_const

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- **The Gram operator of a frame is invertible.** -/
theorem isUnit_gramOp {x : B} (hx : x ∈ τ.baseSet) : IsUnit (gramOp τ eb x) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective ((gramOp τ eb x) : (ι → ℝ) → (ι → ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha'
    set u : E x := ∑ j, a j • frame τ eb j x with hu
    have hzero : ∀ i, ⟪frame τ eb i x, u⟫ = 0 := by
      intro i
      rw [hu, inner_sum]
      have : ∀ j, ⟪frame τ eb i x, a j • frame τ eb j x⟫ = gram τ eb i j x * a j := by
        intro j
        rw [real_inner_smul_right, gram]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ this j), ← gramOp_apply τ eb x a i, ha']
      rfl
    have hu0 : u = 0 := by
      refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
      rw [real_inner_comm]
      exact hzero i
    have hli := (frameBasis τ eb hx).linearIndependent
    have hrep : ∑ j, a j • (frameBasis τ eb hx) j = 0 := by
      rw [Finset.sum_congr rfl (fun j _ ↦ by rw [frameBasis_apply])]
      exact hu0
    have hzeroa := (Fintype.linearIndependent_iff.1 hli) a hrep
    funext k
    exact hzeroa k
  refine ⟨hinj, ?_⟩
  have hlin : Function.Injective ((gramOp τ eb x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) → (ι → ℝ)) :=
    hinj
  exact (LinearMap.injective_iff_surjective).1 hlin

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- On a manifold base, inversion preserves the `C^n` regularity of an invertible Gram operator.
Unlike the Euclidean `ContDiffAt` version, this keeps the manifold source model explicit. -/
theorem contMDiffAt_inverse_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} {x : B} (hx : x ∈ τ.baseSet)
    (hgram : ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x := by
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx
  have hinv : ContMDiffAt 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ))
      𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n Ring.inverse (gramOp τ eb x) := by
    rw [← hu]
    exact (contDiffAt_ringInverse ℝ u).contMDiffAt
  exact hinv.comp x hgram

omit [IsContinuousRiemannianBundle F E] in
/-- The actual atlas frame makes the inverse Gram operator `C^n` at each base-set point. -/
theorem contMDiffAt_inverse_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x :=
  contMDiffAt_inverse_gramOp_of_contMDiff_frame τ eb IB hx
    (contMDiffAt_gramOp_of_atlas τ eb IB hx)

omit [IsContinuousRiemannianBundle F E] in
/-- Solving a Gram system on an atlas chart preserves the `C^n` regularity of its coordinate
right-hand side.  This is the local Riesz-coordinate conclusion; it does not yet identify that
right-hand side with the derivative coordinates of a particular scalar field. -/
theorem contMDiffAt_inverse_gramOp_apply_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet)
    {c : B → (ι → ℝ)} (hc : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n c x) :
    ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n
      (fun y ↦ Ring.inverse (gramOp τ eb y) (c y)) x :=
  (contMDiffAt_inverse_gramOp_of_atlas τ eb IB hx).clm_apply hc

omit [IsContinuousRiemannianBundle F E] in
/-- A vector field characterized by a metric-dual coordinate system is `C^n` at a manifold-base
point when that coordinate system and the local frame are `C^n`.  This is the bundle-level
assembly part of smooth fibrewise Riesz raising: unlike the Euclidean-base corollary below, the
source model is arbitrary.  It still requires the displayed covector-coordinate regularity and
does not assert that a differentiated metric tensor supplies it. -/
theorem contMDiffAt_gradient_of_contMDiff_frame_manifold
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} {x : B} (hx : x ∈ τ.baseSet)
    [IsContMDiffRiemannianBundle IB n F E]
    {X : Π y : B, E y} {c : B → (ι → ℝ)}
    (hdual : ∀ y i, c y i = ⟪X y, frame τ eb i y⟫)
    (hframe : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x)
    (hc : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n c x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (X y : TotalSpace F E)) x := by
  let a : B → (ι → ℝ) := fun y ↦ Ring.inverse (gramOp τ eb y) (c y)
  have hgram : ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x :=
    contMDiffAt_gramOp_of_contMDiff_frame τ eb IB hframe
  have ha : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n a x := by
    exact (contMDiffAt_inverse_gramOp_of_contMDiff_frame τ eb IB hx hgram).clm_apply hc
  have hcoeff : ∀ i, ContMDiffAt IB 𝓘(ℝ, ℝ) n (fun y ↦ a y i) x := by
    intro i
    exact (contMDiffAt_pi_space.mp ha) i
  have hsum : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ ((∑ i, a y i • frame τ eb i y : E y) : TotalSpace F E)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (hcoeff i).smul_section (hframe i)
  have hEq : ∀ y ∈ τ.baseSet, X y = ∑ j, a y j • frame τ eb j y := by
    intro y hy
    apply eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← hdual y i, sum_inner]
    have hterm : ∀ j, ⟪a y j • frame τ eb j y, frame τ eb i y⟫ =
        gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply τ eb y (a y) i]
    have hsolve : gramOp τ eb y (a y) = c y := by
      have h1 : ((gramOp τ eb y) * Ring.inverse (gramOp τ eb y)) (c y)
          = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_gramOp τ eb hy)]
      exact h1
    exact (congrFun hsolve i).symm
  apply hsum.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (hEq y hy)

set_option linter.unusedSectionVars false in
/-- the length of a frame vector is continuous on the base set -/
theorem continuousOn_norm_frame (i : ι) :
    ContinuousOn (fun x ↦ ‖frame τ eb i x‖) τ.baseSet := by
  have h := continuousOn_gram τ eb i i
  refine (Real.continuous_sqrt.comp_continuousOn h).congr (fun x _ ↦ ?_)
  show ‖frame τ eb i x‖ = √(inner ℝ (frame τ eb i x) (frame τ eb i x))
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

section ContinuousGramSchmidtFin2

/-- The scalar coefficient of the second Gram--Schmidt projection is continuous on the given
trivialization base set. -/
theorem continuousOn_projectionCoeffFin2 (eb : Basis (Fin 2) ℝ F) :
    ContinuousOn (fun x ↦ inner ℝ (frame τ eb 0 x) (frame τ eb 1 x) /
      ‖frame τ eb 0 x‖ ^ 2) τ.baseSet := by
  apply ContinuousOn.div
  · exact continuousOn_gram τ eb 0 1
  · exact (continuousOn_norm_frame τ eb 0).pow 2
  · intro x hx
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (frame_ne_zero τ eb hx 0))

/-- The unnormalized second Gram--Schmidt vector is a continuous local section. -/
theorem continuousOn_orthogonalizedFrameFin2 (eb : Basis (Fin 2) ℝ F) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (orthogonalizedFrameFin2 τ eb x)) τ.baseSet := by
  have h := continuousOn_two_smul_frame τ eb
    (a := fun x ↦ -(inner ℝ (frame τ eb 0 x) (frame τ eb 1 x) /
      ‖frame τ eb 0 x‖ ^ 2)) (b := fun _ ↦ 1)
    (continuousOn_projectionCoeffFin2 τ eb |>.neg) continuousOn_const 0 1
  refine h.congr (fun x _ ↦ ?_)
  simp [orthogonalizedFrameFin2, sub_eq_add_neg, neg_smul, add_comm]

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- The second local Gram--Schmidt direction is never zero on the trivialization base set. -/
theorem orthogonalizedFrameFin2_ne_zero [FiniteDimensional ℝ F] (eb : Basis (Fin 2) ℝ F) {x : B}
    (hx : x ∈ τ.baseSet) : orthogonalizedFrameFin2 τ eb x ≠ 0 := by
  rw [← gramSchmidt_one_eq_orthogonalizedFrameFin2 τ eb x]
  exact InnerProductSpace.gramSchmidt_ne_zero 1 (frame_linearIndependentFin2 τ eb hx)

/-- The reciprocal length of the second Gram--Schmidt vector is continuous on the local base. -/
theorem continuousOn_inv_norm_orthogonalizedFrameFin2 [FiniteDimensional ℝ F]
    (eb : Basis (Fin 2) ℝ F) :
    ContinuousOn (fun x ↦ ‖orthogonalizedFrameFin2 τ eb x‖⁻¹) τ.baseSet := by
  have hnorm : ContinuousOn (fun x ↦ ‖orthogonalizedFrameFin2 τ eb x‖) τ.baseSet := by
    have h := ContinuousOn.inner_bundle (continuousOn_orthogonalizedFrameFin2 τ eb)
      (continuousOn_orthogonalizedFrameFin2 τ eb)
    refine (Real.continuous_sqrt.comp_continuousOn h).congr (fun x _ ↦ ?_)
    show ‖orthogonalizedFrameFin2 τ eb x‖ =
      √(inner ℝ (orthogonalizedFrameFin2 τ eb x) (orthogonalizedFrameFin2 τ eb x))
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact hnorm.inv₀ (fun _ hx ↦
    norm_ne_zero_iff.mpr (orthogonalizedFrameFin2_ne_zero τ eb hx))

/-- The normalized second Gram--Schmidt vector.  This is a local section, not a global frame. -/
def normalizedOrthogonalizedFrameFin2 (eb : Basis (Fin 2) ℝ F) (x : B) : E x :=
  ‖orthogonalizedFrameFin2 τ eb x‖⁻¹ • orthogonalizedFrameFin2 τ eb x

/-- The normalized second Gram--Schmidt vector is continuous on the actual local base set. -/
theorem continuousOn_normalizedOrthogonalizedFrameFin2 [FiniteDimensional ℝ F]
    (eb : Basis (Fin 2) ℝ F) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (normalizedOrthogonalizedFrameFin2 τ eb x))
      τ.baseSet := by
  have hinv := continuousOn_inv_norm_orthogonalizedFrameFin2 τ eb
  have hproj := continuousOn_projectionCoeffFin2 τ eb
  have h := continuousOn_two_smul_frame τ eb
    (a := fun x ↦ -(‖orthogonalizedFrameFin2 τ eb x‖⁻¹ *
      (inner ℝ (frame τ eb 0 x) (frame τ eb 1 x) / ‖frame τ eb 0 x‖ ^ 2)))
    (b := fun x ↦ ‖orthogonalizedFrameFin2 τ eb x‖⁻¹)
    ((hinv.mul hproj).neg) hinv 0 1
  refine h.congr (fun x _ ↦ ?_)
  simp only [normalizedOrthogonalizedFrameFin2, orthogonalizedFrameFin2]
  congr 1
  module

/-- The canonical local Gram--Schmidt orthonormal frame, represented as a family of sections. -/
def gramSchmidtFrameFin2 (eb : Basis (Fin 2) ℝ F) (i : Fin 2) (x : B) : E x :=
  InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ frame τ eb j x) i

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- The first canonical Gram--Schmidt section is the normalized first local-frame vector. -/
theorem gramSchmidtNormed_zero_eq_normalizedFrameFin2 (eb : Basis (Fin 2) ℝ F) (x : B) :
    gramSchmidtFrameFin2 τ eb 0 x = ‖frame τ eb 0 x‖⁻¹ • frame τ eb 0 x := by
  unfold gramSchmidtFrameFin2 InnerProductSpace.gramSchmidtNormed
  have hzero : InnerProductSpace.gramSchmidt ℝ (fun i ↦ frame τ eb i x) 0 =
      frame τ eb 0 x := by
    change InnerProductSpace.gramSchmidt ℝ (fun i ↦ frame τ eb i x) (⊥ : Fin 2) =
      frame τ eb (⊥ : Fin 2) x
    exact InnerProductSpace.gramSchmidt_bot ℝ (fun i ↦ frame τ eb i x)
  rw [hzero]
  norm_num

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- The second canonical Gram--Schmidt section is the normalized explicit projection vector. -/
theorem gramSchmidtNormed_one_eq_normalizedOrthogonalizedFrameFin2
    (eb : Basis (Fin 2) ℝ F) (x : B) :
    gramSchmidtFrameFin2 τ eb 1 x = normalizedOrthogonalizedFrameFin2 τ eb x := by
  unfold gramSchmidtFrameFin2 InnerProductSpace.gramSchmidtNormed
  rw [gramSchmidt_one_eq_orthogonalizedFrameFin2]
  unfold normalizedOrthogonalizedFrameFin2
  norm_num

/-- Every section of the canonical two-dimensional Gram--Schmidt frame is continuous on the
actual trivialization base set.  This is local, and does not extend the frame off that base set. -/
theorem continuousOn_gramSchmidtFrameFin2 [FiniteDimensional ℝ F]
    (eb : Basis (Fin 2) ℝ F) (i : Fin 2) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (gramSchmidtFrameFin2 τ eb i x)) τ.baseSet := by
  fin_cases i
  · refine (continuousOn_normalized_frame τ eb 0).congr (fun x _ ↦ ?_)
    simpa using congrArg (TotalSpace.mk' F x)
      (gramSchmidtNormed_zero_eq_normalizedFrameFin2 τ eb x)
  · refine (continuousOn_normalizedOrthogonalizedFrameFin2 τ eb).congr (fun x _ ↦ ?_)
    simpa using congrArg (TotalSpace.mk' F x)
      (gramSchmidtNormed_one_eq_normalizedOrthogonalizedFrameFin2 τ eb x)

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- Fibrewise, the canonical local Gram--Schmidt frame is genuinely orthonormal. -/
theorem orthonormal_gramSchmidtFrameFin2 [FiniteDimensional ℝ F]
    (eb : Basis (Fin 2) ℝ F) {x : B} (hx : x ∈ τ.baseSet) :
    Orthonormal ℝ (fun i ↦ gramSchmidtFrameFin2 τ eb i x) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (frame_linearIndependentFin2 τ eb hx)

end ContinuousGramSchmidtFin2

/-! ## 3. Components control the norm, pointwise -/

set_option linter.unusedSectionVars false in
/-- **A covector is controlled by its components along the frame.**  At a single point this is
plain linear algebra — the frame is a basis, so the coordinate functionals are bounded — and no
continuity in the base point is involved. -/
theorem exists_norm_le_sum_components {x : B} (hx : x ∈ τ.baseSet) :
    ∃ K : ι → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ ξ : E x →L[ℝ] ℝ, ‖ξ‖ ≤ ∑ i, K i * |ξ (frame τ eb i x)| := by
  have hfin : FiniteDimensional ℝ (E x) := Module.Finite.of_basis (frameBasis τ eb hx)
  have _ := hfin
  refine ⟨fun i ↦ ‖LinearMap.toContinuousLinearMap ((frameBasis τ eb hx).coord i)‖,
    fun i ↦ norm_nonneg _, fun ξ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg (fun i _ ↦ by positivity)) (fun w ↦ ?_)
  have hxi : ξ w = ∑ i, (frameBasis τ eb hx).repr w i * ξ (frame τ eb i x) := by
    conv_lhs => rw [← (frameBasis τ eb hx).sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul, frameBasis_apply]
    simp
  rw [hxi, Real.norm_eq_abs]
  calc |∑ i, (frameBasis τ eb hx).repr w i * ξ (frame τ eb i x)|
      ≤ ∑ i, |(frameBasis τ eb hx).repr w i * ξ (frame τ eb i x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(frameBasis τ eb hx).repr w i| * |ξ (frame τ eb i x)| :=
        Finset.sum_congr rfl (fun i _ ↦ abs_mul _ _)
    _ ≤ ∑ i, (‖LinearMap.toContinuousLinearMap ((frameBasis τ eb hx).coord i)‖ * ‖w‖)
          * |ξ (frame τ eb i x)| := by
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hco : (frameBasis τ eb hx).repr w i
            = LinearMap.toContinuousLinearMap ((frameBasis τ eb hx).coord i) w := rfl
        rw [hco, ← Real.norm_eq_abs]
        exact (LinearMap.toContinuousLinearMap ((frameBasis τ eb hx).coord i)).le_opNorm w
    _ = (∑ i, ‖LinearMap.toContinuousLinearMap ((frameBasis τ eb hx).coord i)‖
          * |ξ (frame τ eb i x)|) * ‖w‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)

set_option linter.unusedSectionVars false in
/-- **If the components go to zero, so does the norm.**  The pointwise step of the closability
argument: it converts "every component of `dfₙ` tends to `0`" into "`|dfₙ|_g` tends to `0`". -/
theorem tendsto_norm_of_tendsto_components {x : B} (hx : x ∈ τ.baseSet)
    {ξ : ℕ → (E x →L[ℝ] ℝ)}
    (h : ∀ i, Filter.Tendsto (fun n ↦ ξ n (frame τ eb i x)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ‖ξ n‖) Filter.atTop (nhds 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_le_sum_components τ eb hx
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hbound (ξ n)) ?_
  have hsum : Filter.Tendsto (fun n ↦ ∑ i, K i * |ξ n (frame τ eb i x)|) Filter.atTop
      (nhds (∑ i : ι, 0)) := by
    refine tendsto_finsetSum _ (fun i _ ↦ ?_)
    have hi := (h i).abs
    rw [abs_zero] at hi
    simpa using hi.const_mul (K i)
  simpa using hsum

/-! ## 4. Raising an index preserves continuity -/

/-- **The metric dual of a covector field with continuous components is a continuous section.**
This is the statement Mathlib is missing: the fibrewise Riesz isomorphism of a Riemannian bundle
varies continuously with the base point. -/
theorem continuousAt_gradient {ξ : Π x : B, E x →L[ℝ] ℝ} {X : Π x : B, E x}
    (hX : ∀ (x : B) (w : E x), ξ x w = ⟪X x, w⟫)
    {x₀ : B} (hx₀ : x₀ ∈ τ.baseSet)
    (hc : ∀ i, ContinuousAt (fun x ↦ ξ x (frame τ eb i x)) x₀) :
    ContinuousAt (fun x ↦ (X x : TotalSpace F E)) x₀ := by
  set c : B → (ι → ℝ) := fun x i ↦ ξ x (frame τ eb i x) with hcdef
  have hcc : ContinuousAt c x₀ := continuousAt_pi.2 hc
  set a : B → (ι → ℝ) := fun x ↦ Ring.inverse (gramOp τ eb x) (c x) with hadef
  -- the coordinates are continuous at `x₀`
  have hgop : ContinuousAt (gramOp τ eb) x₀ :=
    (continuousOn_gramOp τ eb).continuousAt (τ.open_baseSet.mem_nhds hx₀)
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx₀
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (gramOp τ eb x)) x₀ := by
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact this.comp hgop
  have haa : ContinuousAt a x₀ :=
    (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hinv.prodMk hcc)
  -- on the base set the gradient is the frame combination with those coordinates
  have hEq : ∀ x ∈ τ.baseSet, X x = τ.symmL ℝ x (combo eb (a x)) := by
    intro x hx
    refine eq_of_inner_frame_eq τ eb hx (fun i ↦ ?_)
    have hsolve : gramOp τ eb x (a x) = c x := by
      have h1 : ((gramOp τ eb x) * (Ring.inverse (gramOp τ eb x))) (c x)
          = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) (c x) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_gramOp τ eb hx)]
      exact h1
    have hright : ⟪τ.symmL ℝ x (combo eb (a x)), frame τ eb i x⟫ = c x i := by
      have hexp : τ.symmL ℝ x (combo eb (a x)) = ∑ j, a x j • frame τ eb j x := by
        rw [combo_apply, map_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [map_smul]
        rfl
      rw [hexp, sum_inner]
      have hterm : ∀ j, ⟪a x j • frame τ eb j x, frame τ eb i x⟫ = gram τ eb i j x * a x j := by
        intro j
        rw [real_inner_smul_left, gram, real_inner_comm]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply τ eb x (a x) i, hsolve]
    rw [hright, ← hX x (frame τ eb i x)]
  -- and that expression is continuous
  have hsec : ContinuousAt
      (fun x ↦ (TotalSpace.mk' F x (τ.symm x (combo eb (a x))))) x₀ := by
    have hpair : ContinuousAt (fun x : B ↦ (x, combo eb (a x))) x₀ :=
      continuousAt_id.prodMk ((combo eb).continuous.continuousAt.comp haa)
    have hopen : IsOpen (τ.baseSet ×ˢ (univ : Set F)) := τ.open_baseSet.prod isOpen_univ
    have hCA : ContinuousAt (fun z : B × F ↦ (TotalSpace.mk' F z.1 (τ.symm z.1 z.2)))
        (x₀, combo eb (a x₀)) :=
      τ.continuousOn_symm.continuousAt (hopen.mem_nhds ⟨hx₀, mem_univ _⟩)
    exact ContinuousAt.comp (x := x₀) hCA hpair
  refine hsec.congr ?_
  filter_upwards [τ.open_baseSet.mem_nhds hx₀] with x hx
  rw [hEq x hx]
  simp [τ.symmL_apply hx]

/-! ## 5. The bound, uniform on a compact

§3 controls a covector by its components at a single point, with a constant depending on that
point.  A gluing argument needs one constant for a whole compact piece — otherwise "each component
is small in `L²`" does not give "`|df|_g` is small".  The constant is `√‖(gram)⁻¹‖`, and it is
bounded on a compact because inverting is continuous. -/

/-- Inverting the Gram operator is continuous on the base set. -/
theorem continuousOn_inverse_gramOp :
    ContinuousOn (fun x ↦ Ring.inverse (gramOp τ eb x)) τ.baseSet := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hgop : ContinuousAt (gramOp τ eb) x :=
    (continuousOn_gramOp τ eb).continuousAt (τ.open_baseSet.mem_nhds hx)
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx
  have hcont := NormedRing.inverse_continuousAt u
  rw [hu] at hcont
  exact hcont.comp hgop

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- At a point where the Gram operator is invertible, inversion preserves every available
Euclidean `C^n` regularity of that operator.  This is the differentiable counterpart of
`continuousOn_inverse_gramOp`; it is deliberately conditional on regularity of `gramOp`, which
must still be supplied from a correspondingly smooth Riemannian metric. -/
theorem contDiffAt_inverse_gramOp [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : B} (hx : x ∈ τ.baseSet)
    {n : WithTop ℕ∞} (hgram : ContDiffAt ℝ n (gramOp τ eb) x) :
    ContDiffAt ℝ n (fun y ↦ Ring.inverse (gramOp τ eb y)) x := by
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx
  have hinv : ContDiffAt ℝ n Ring.inverse (gramOp τ eb x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hinv.comp x hgram

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- Solving the Gram system preserves `C^n` at an invertible point.  The statement concerns the
finite-dimensional coordinate vector only; it does not yet assert a differentiable bundle
gradient, which additionally needs the smooth frame/trivialization assembly. -/
theorem contDiffAt_inverse_gramOp_apply [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : B} (hx : x ∈ τ.baseSet)
    {n : WithTop ℕ∞} {c : B → (ι → ℝ)}
    (hgram : ContDiffAt ℝ n (gramOp τ eb) x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y ↦ Ring.inverse (gramOp τ eb y) (c y)) x := by
  have hinv := contDiffAt_inverse_gramOp τ eb hx hgram
  exact (isBoundedBilinearMap_apply.contDiff.contDiffAt).comp x (hinv.prodMk hc)

/-- In a Euclidean base chart, a smooth Riemannian metric and a `C^n` local frame make the
coordinate Riesz solve `G⁻¹c` `C^n`.  This composes the metric/frame Gram calculation with
matrix inversion; it does not assemble these coordinates into a `C^n` bundle section. -/
theorem contDiffAt_inverse_gramOp_apply_of_contMDiff_frame
    {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {E : D → Type*} [TopologicalSpace (TotalSpace F E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : Trivialization F (π F E)) [σ.IsLinear ℝ] (fb : Basis κ ℝ F)
    {x : D} (hx : x ∈ σ.baseSet) {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, D) n F E]
    (hframe : ∀ i, ContMDiffAt 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame σ fb i y : TotalSpace F E)) x)
    {c : D → (κ → ℝ)} (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y ↦ Ring.inverse (gramOp σ fb y) (c y)) x := by
  apply contDiffAt_inverse_gramOp_apply σ fb hx _ hc
  exact (contMDiffAt_gramOp_of_contMDiff_frame σ fb 𝓘(ℝ, D) hframe).contDiffAt

/-- A vector field characterized by a metric-dual coordinate system is `C^n` at a Euclidean
base point when that coordinate system and the local frame are `C^n`.  This is genuine bundle
assembly from the local Riesz solution, but its frame and covector-coordinate regularity inputs
remain explicit. -/
theorem contMDiffAt_gradient_of_contMDiff_frame
    {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {E : D → Type*} [TopologicalSpace (TotalSpace F E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : Trivialization F (π F E)) [σ.IsLinear ℝ] (fb : Basis κ ℝ F)
    {x : D} (hx : x ∈ σ.baseSet) {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, D) n F E]
    {X : Π y : D, E y} {c : D → (κ → ℝ)}
    (hdual : ∀ y i, c y i = ⟪X y, frame σ fb i y⟫)
    (hframe : ∀ i, ContMDiffAt 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame σ fb i y : TotalSpace F E)) x)
    (hc : ContDiffAt ℝ n c x) :
    ContMDiffAt 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) n
      (fun y ↦ (X y : TotalSpace F E)) x := by
  let a : D → (κ → ℝ) := fun y ↦ Ring.inverse (gramOp σ fb y) (c y)
  have ha : ContDiffAt ℝ n a x := by
    exact contDiffAt_inverse_gramOp_apply_of_contMDiff_frame σ fb hx hframe hc
  have hcoeff : ∀ i, ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, ℝ) n (fun y ↦ a y i) x := by
    intro i
    exact ((contDiffAt_apply ℝ (fun _ : κ => ℝ) i (a x)).comp x ha).contMDiffAt
  have hsum : ContMDiffAt 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, F)) n
      (fun y ↦ ((∑ i, a y i • frame σ fb i y : E y) : TotalSpace F E)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (hcoeff i).smul_section (hframe i)
  have hEq : ∀ y ∈ σ.baseSet, X y = ∑ j, a y j • frame σ fb j y := by
    intro y hy
    apply eq_of_inner_frame_eq σ fb hy
    intro i
    rw [← hdual y i, sum_inner]
    have hterm : ∀ j, ⟪a y j • frame σ fb j y, frame σ fb i y⟫ =
        gram σ fb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply σ fb y (a y) i]
    have hsolve : gramOp σ fb y (a y) = c y := by
      have h1 : ((gramOp σ fb y) * Ring.inverse (gramOp σ fb y)) (c y)
          = (1 : (κ → ℝ) →L[ℝ] (κ → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_gramOp σ fb hy)]
      exact h1
    exact (congrFun hsolve i).symm
  apply hsum.congr_of_eventuallyEq
  filter_upwards [σ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (hEq y hy)

set_option linter.unusedSectionVars false in
/-- Pointwise, with an explicit constant: the norm of a covector is at most
`√‖(gram)⁻¹‖` times the sum of the absolute values of its components in the frame. -/
theorem norm_le_sqrt_inverse_gramOp_mul_sum {x : B} (hx : x ∈ τ.baseSet) (ξ : E x →L[ℝ] ℝ) :
    ‖ξ‖ ≤ Real.sqrt ‖Ring.inverse (gramOp τ eb x)‖ * ∑ i, |ξ (frame τ eb i x)| := by
  set c : ι → ℝ := fun i ↦ ξ (frame τ eb i x) with hc
  set a : ι → ℝ := Ring.inverse (gramOp τ eb x) c with ha
  set X : E x := ∑ j, a j • frame τ eb j x with hX
  -- `a` solves the linear system
  have hsolve : gramOp τ eb x a = c := by
    have h1 : ((gramOp τ eb x) * (Ring.inverse (gramOp τ eb x))) c
        = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) c := by
      rw [Ring.mul_inverse_cancel _ (isUnit_gramOp τ eb hx)]
    exact h1
  -- hence `X` has the prescribed inner products with the frame
  have hframe : ∀ i, ⟪X, frame τ eb i x⟫ = c i := by
    intro i
    rw [hX, sum_inner]
    have hterm : ∀ j, ⟪a j • frame τ eb j x, frame τ eb i x⟫ = gram τ eb i j x * a j := by
      intro j
      rw [real_inner_smul_left, gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply τ eb x a i, hsolve]
  -- so `X` is the metric dual of `ξ`
  have hdual : ∀ w : E x, ξ w = ⟪X, w⟫ := by
    have hlin : (ξ : E x →ₗ[ℝ] ℝ) = ((innerSL ℝ X : E x →L[ℝ] ℝ) : E x →ₗ[ℝ] ℝ) := by
      refine (frameBasis τ eb hx).ext (fun i ↦ ?_)
      rw [frameBasis_apply]
      show ξ (frame τ eb i x) = ⟪X, frame τ eb i x⟫
      exact (hframe i).symm
    intro w
    exact congrFun (congrArg (fun f : E x →ₗ[ℝ] ℝ ↦ (f : E x → ℝ)) hlin) w
  -- Cauchy-Schwarz: the operator norm of `ξ` is at most `‖X‖`
  have hxiX : ‖ξ‖ ≤ ‖X‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun w ↦ ?_)
    rw [Real.norm_eq_abs, hdual w]
    exact abs_real_inner_le_norm X w
  -- and `‖X‖² = ξ X = ∑ aⱼ cⱼ`
  have hnormsq : ‖X‖ ^ 2 = ∑ j, a j * c j := by
    have h2 : ξ X = ∑ j, a j * c j := by
      rw [hX, map_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_smul, smul_eq_mul]
    rw [← real_inner_self_eq_norm_sq, ← hdual X, h2]
  set Sc : ℝ := ∑ i, |c i| with hSc
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have hcnorm : ‖c‖ ≤ Sc := by
    refine (pi_norm_le_iff_of_nonneg hSc0).2 (fun i ↦ ?_)
    rw [Real.norm_eq_abs, hSc]
    exact Finset.single_le_sum (f := fun i ↦ |c i|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hanorm : ‖a‖ ≤ ‖Ring.inverse (gramOp τ eb x)‖ * Sc := by
    calc ‖a‖ ≤ ‖Ring.inverse (gramOp τ eb x)‖ * ‖c‖ :=
          (Ring.inverse (gramOp τ eb x)).le_opNorm c
      _ ≤ ‖Ring.inverse (gramOp τ eb x)‖ * Sc := mul_le_mul_of_nonneg_left hcnorm (norm_nonneg _)
  have hbound : ‖X‖ ^ 2 ≤ ‖Ring.inverse (gramOp τ eb x)‖ * Sc ^ 2 := by
    rw [hnormsq]
    calc ∑ j, a j * c j ≤ ∑ j, ‖a‖ * |c j| := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          calc a j * c j ≤ |a j * c j| := le_abs_self _
            _ = |a j| * |c j| := abs_mul _ _
            _ ≤ ‖a‖ * |c j| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [← Real.norm_eq_abs]
                exact norm_le_pi_norm a j
      _ = ‖a‖ * Sc := by rw [hSc, Finset.mul_sum]
      _ ≤ (‖Ring.inverse (gramOp τ eb x)‖ * Sc) * Sc := mul_le_mul_of_nonneg_right hanorm hSc0
      _ = ‖Ring.inverse (gramOp τ eb x)‖ * Sc ^ 2 := by ring
  have hfin : ‖X‖ ≤ Real.sqrt ‖Ring.inverse (gramOp τ eb x)‖ * Sc := by
    have hrhs : 0 ≤ Real.sqrt ‖Ring.inverse (gramOp τ eb x)‖ * Sc :=
      mul_nonneg (Real.sqrt_nonneg _) hSc0
    have hsq : ‖X‖ ^ 2 ≤ (Real.sqrt ‖Ring.inverse (gramOp τ eb x)‖ * Sc) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact hbound
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs] at hs
  exact hxiX.trans hfin

set_option linter.unusedSectionVars false in
/-- **Uniform coordinate bound on a compact subset of the base set.**  There is one constant
`C`, independent of the point, controlling every covector by the sum of the absolute values of
its components along the frame of the trivialization. -/
theorem exists_uniform_coord_bound {S : Set B} (hS : IsCompact S) (hSsub : S ⊆ τ.baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ ξ : E x →L[ℝ] ℝ,
      ‖ξ‖ ≤ C * ∑ i, |ξ (frame τ eb i x)| := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, le_rfl, fun x hx ↦ absurd hx (by simp [he])⟩
  · obtain ⟨x₀, hx₀S, hmax⟩ :=
      hS.exists_isMaxOn hne ((continuousOn_inverse_gramOp τ eb).norm.mono hSsub)
    refine ⟨Real.sqrt ‖Ring.inverse (gramOp τ eb x₀)‖, Real.sqrt_nonneg _, fun x hx ξ ↦ ?_⟩
    refine (norm_le_sqrt_inverse_gramOp_mul_sum τ eb (hSsub hx) ξ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _))
    exact Real.sqrt_le_sqrt (hmax hx)

omit [IsContinuousRiemannianBundle F E] in
/-- A fibrewise linear action is `C^n` at a point once its values on an actual local source
frame are `C^n`.  The proof assembles the coordinate matrix in the Hom bundle and therefore
does not posit any regularity of the action beyond those explicit frame-value hypotheses. -/
theorem contMDiffAt_hom_of_contMDiff_apply_frame
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : B → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
    [FiberBundle G W] [VectorBundle ℝ G W]
    [FiniteDimensional ℝ G] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (gb : Module.Basis κ ℝ G)
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n G W IB]
    [ContMDiffVectorBundle n F E IB]
    {A : ∀ y : B, W y →L[ℝ] E y} {x : B}
    (happly : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (A y (frame (trivializationAt G W x) gb i y) : TotalSpace F E)) x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun y ↦ (TotalSpace.mk' (G →L[ℝ] F) y (A y))) x := by
  have hxτ : x ∈ (trivializationAt G W x).baseSet := mem_baseSet_trivializationAt G W x
  let η := trivializationAt F E x
  have hxη : x ∈ η.baseSet := mem_baseSet_trivializationAt F E x
  let c : κ → B → F := fun i y ↦
    (η ⟨y, A y (frame (trivializationAt G W x) gb i y)⟩).2
  have hc : ∀ i, ContMDiffAt IB 𝓘(ℝ, F) n (c i) x := by
    intro i
    exact (η.contMDiffAt_section_iff hxη).mp (happly i)
  let L : B → G →L[ℝ] F := fun y ↦ ∑ i,
    (LinearMap.toContinuousLinearMap (gb.coord i)).smulRight (c i y)
  have hL : ContMDiffAt IB 𝓘(ℝ, G →L[ℝ] F) n L x := by
    apply contMDiffAt_finsetSum
    intro i _
    change ContMDiffAt IB 𝓘(ℝ, G →L[ℝ] F) n
      (fun y ↦ (LinearMap.toContinuousLinearMap (gb.coord i)).smulRight (c i y)) x
    exact ((ContinuousLinearMap.smulRightL ℝ G F).contMDiffAt.comp x
      contMDiffAt_const).clm_apply (hc i)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply hL.congr_of_eventuallyEq
  filter_upwards [(trivializationAt G W x).open_baseSet.mem_nhds hxτ,
    η.open_baseSet.mem_nhds hxη] with y hy hη
  rw [ContinuousLinearMap.inCoordinates_eq hy hη]
  ext z
  rw [← gb.sum_repr z]
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul]
  have hsource : ∀ i : κ,
      (((trivializationAt G W x).continuousLinearEquivAt ℝ y hy).symm : G →L[ℝ] W y) (gb i) =
        frame (trivializationAt G W x) gb i y := by
    intro i
    rw [(trivializationAt G W x).symm_continuousLinearEquivAt_eq' hy]
    rfl
  have htarget : ∀ i, (η.continuousLinearEquivAt ℝ y hη : E y →L[ℝ] F)
      (A y (frame (trivializationAt G W x) gb i y)) = c i y := by
    intro i
    change (η.continuousLinearEquivAt ℝ y hη : E y →L[ℝ] F)
      (A y (frame (trivializationAt G W x) gb i y)) =
        (η ⟨y, A y (frame (trivializationAt G W x) gb i y)⟩).2
    rw [η.apply_eq_prod_continuousLinearEquivAt ℝ y hη]
    rfl
  have hLbasis : ∀ i, L y (gb i) = c i y := by
    intro i
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      simp [hij]
    · simp
  apply Finset.sum_congr rfl
  intro i _
  rw [hsource i, htarget i, hLbasis i]

end SteklovLean.RiemannianGradient

section AxiomCheck
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_frame
/-- info: 'SteklovLean.RiemannianGradient.frame_eq_localFrame_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.frame_eq_localFrame_of_mem
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_frame_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_frame_of_mem
/-- info: 'SteklovLean.RiemannianGradient.exists_contMDiff_global_germ_of_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.exists_contMDiff_global_germ_of_contMDiffOn
/-- info: 'SteklovLean.RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_smul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_smul_frame
/-- info: 'SteklovLean.RiemannianGradient.frame_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.frame_ne_zero
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_inv_norm_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_inv_norm_frame
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_normalized_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_normalized_frame
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_two_smul_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_two_smul_frame
/-- info: 'SteklovLean.RiemannianGradient.gramSchmidt_one_eq_orthogonalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.gramSchmidt_one_eq_orthogonalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_projectionCoeffFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_projectionCoeffFin2
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_orthogonalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_orthogonalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.orthogonalizedFrameFin2_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.orthogonalizedFrameFin2_ne_zero
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_inv_norm_orthogonalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_inv_norm_orthogonalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_normalizedOrthogonalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_normalizedOrthogonalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.gramSchmidtNormed_zero_eq_normalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.gramSchmidtNormed_zero_eq_normalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.gramSchmidtNormed_one_eq_normalizedOrthogonalizedFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.gramSchmidtNormed_one_eq_normalizedOrthogonalizedFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_gramSchmidtFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_gramSchmidtFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.orthonormal_gramSchmidtFrameFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.orthonormal_gramSchmidtFrameFin2
/-- info: 'SteklovLean.RiemannianGradient.gramSchmidtOrthonormalBasisFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.gramSchmidtOrthonormalBasisFin2
/-- info: 'SteklovLean.RiemannianGradient.frame_linearIndependentFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.frame_linearIndependentFin2
/-- info: 'SteklovLean.RiemannianGradient.gramSchmidtOrthonormalBasisFin2_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.gramSchmidtOrthonormalBasisFin2_apply
/-- info: 'SteklovLean.RiemannianGradient.isUnit_gramOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.isUnit_gramOp
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_gramOp_of_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_gramOp_of_atlas
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_of_contMDiff_frame
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_of_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_of_atlas
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas
/-- info: 'SteklovLean.RiemannianGradient.continuousOn_norm_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousOn_norm_frame
/-- info: 'SteklovLean.RiemannianGradient.exists_norm_le_sum_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.exists_norm_le_sum_components
/-- info: 'SteklovLean.RiemannianGradient.tendsto_norm_of_tendsto_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.tendsto_norm_of_tendsto_components
/-- info: 'SteklovLean.RiemannianGradient.continuousAt_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.continuousAt_gradient
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_gramOp_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_gramOp_of_contMDiff_frame
/-- info: 'SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp
/-- info: 'SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp_apply
/-- info: 'SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp_apply_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contDiffAt_inverse_gramOp_apply_of_contMDiff_frame
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame_manifold
/-- info: 'SteklovLean.RiemannianGradient.contMDiffAt_hom_of_contMDiff_apply_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.contMDiffAt_hom_of_contMDiff_apply_frame
/-- info: 'SteklovLean.RiemannianGradient.norm_le_sqrt_inverse_gramOp_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.norm_le_sqrt_inverse_gramOp_mul_sum
/-- info: 'SteklovLean.RiemannianGradient.exists_uniform_coord_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianGradient.exists_uniform_coord_bound
end AxiomCheck
