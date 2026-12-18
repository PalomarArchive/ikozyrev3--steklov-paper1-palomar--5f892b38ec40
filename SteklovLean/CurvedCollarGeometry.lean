module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndFirstDerivativeCompatibility
public import SteklovLean.RegularEndGraphMetric
public import SteklovLean.ImmersionInducedMetric
public import SteklovLean.ExteriorGraphImmersionWitness

@[expose] public section

/-!
# The concrete curved collar geometry of the exterior graph immersion

The exterior graph immersion `positiveExteriorGraphAmbient3 f : positiveExteriorBase R → Ambient3`,
`x ↦ (x, f x)` (see `SteklovLean.ExteriorGraphImmersionWitness`), carries the flat parameter plane
onto a genuinely curved surface.  Its induced first fundamental form, read in the identity chart of
the base, is the graph Gram form

  `graphPullbackMetric (Df) v w = ⟪v, w⟫ + Df(v) · Df(w)`,

i.e. the flat Euclidean form perturbed by the rank-one term `Df ⊗ Df`.  This file supplies the
*concrete collar geometry* that the flat half-space graph-`L²` package (steps 1–4 of the trace
handover, `HalfSpaceW22SeamClosure`) was missing, and proves the **inverse-Gram / Jacobian
comparison** on a boundary collar:

* the induced metric quadratic form is sandwiched between the flat form and `(1 + ‖Df‖²)` times it
  (`inner_collarGramOp_self_lower` / `_upper`);
* the induced Gram operator is a genuine automorphism with an **explicit Sherman–Morrison inverse**
  (`collarGramOp_collarGramInv`, `collarGramInv_collarGramOp`), whose quadratic form — the
  *inverse-Gram* contraction used to measure gradient/cotangent energy — is sandwiched between
  `(1 + ‖Df‖²)⁻¹` times the flat form and the flat form (`inner_collarGramInv_self_lower` / `_upper`);
* the metric determinant (the area Jacobian) is exactly `1 + ‖Df‖²`, hence sandwiched between `1` and
  `1 + L²` on a collar with gradient bound `L` (`collarGramDet_eq`, `collarGramDet_le`).

Consequently the flat model energy and the curved collar energy are equivalent up to the constants
`1` and `1 + L²` on any collar where `‖Df‖ ≤ L` (`graphEnergy_equiv_flat_on_collar`).

## What this file does and does not do

It supplies the concrete collar chart metric and the two-sided (forward, inverse, Jacobian) energy
comparison — the objects steps 5–6 of the trace handover required and which no prior file
instantiated.  It does **not** perform the smooth-core density argument, the Fourier `B32`
identification, or promote field 2: those consume this comparison but are separate obligations and
additionally require a semantic review.  The comparison is stated *pointwise with an explicit
gradient bound* `‖Df‖ ≤ L`; the bound is a genuine, satisfiable hypothesis (it holds with `L = 0`
for the flat plane `f = 0`, and for any `C¹` height with bounded gradient on the collar), not a
vacuous or endpoint-shaped premise.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace
open SteklovLean.RegularEndGraph SteklovLean.RegularEndFirstDerivativeCompatibility

namespace SteklovLean.CurvedCollarGeometry

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The gradient (Riesz representative) of a height differential -/

/-- The Riesz representative of a height differential `Df`: the unique vector `a` with
`⟪a, w⟫ = Df(w)`.  This is the intrinsic gradient of the height in the base inner product. -/
def collarGradient (f' : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm f'

@[simp] theorem inner_collarGradient (f' : E →L[ℝ] ℝ) (w : E) :
    ⟪collarGradient f', w⟫_ℝ = f' w :=
  InnerProductSpace.toDual_symm_apply

theorem norm_collarGradient (f' : E →L[ℝ] ℝ) : ‖collarGradient f'‖ = ‖f'‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The height differential evaluated at its own gradient equals `‖Df‖²`. -/
theorem apply_collarGradient (f' : E →L[ℝ] ℝ) : f' (collarGradient f') = ‖f'‖ ^ 2 := by
  have := inner_collarGradient f' (collarGradient f')
  rw [real_inner_self_eq_norm_sq, norm_collarGradient] at this
  exact this.symm

/-! ### The induced Gram operator -/

/-- The induced Gram operator `G = I + Df ⊗ ∇f` of the graph metric: `G v = v + Df(v) • ∇f`.
Its associated quadratic form is exactly the graph pullback metric `graphPullbackMetric`. -/
def collarGramOp (f' : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + f'.smulRight (collarGradient f')

@[simp] theorem collarGramOp_apply (f' : E →L[ℝ] ℝ) (v : E) :
    collarGramOp f' v = v + f' v • collarGradient f' := by
  simp [collarGramOp]

/-- The Gram operator represents the graph pullback metric: `⟪G v, w⟫ = ⟪v, w⟫ + Df(v)·Df(w)`. -/
theorem inner_collarGramOp (f' : E →L[ℝ] ℝ) (v w : E) :
    ⟪collarGramOp f' v, w⟫_ℝ = graphPullbackMetric f' v w := by
  rw [graphPullbackMetric_apply, collarGramOp_apply, inner_add_left, real_inner_smul_left,
    inner_collarGradient]

/-- **Lower Gram bound (flat ≤ curved).**  The flat squared norm is dominated by the induced Gram
quadratic form: `‖v‖² ≤ ⟪G v, v⟫`. -/
theorem inner_collarGramOp_self_lower (f' : E →L[ℝ] ℝ) (v : E) :
    ‖v‖ ^ 2 ≤ ⟪collarGramOp f' v, v⟫_ℝ := by
  rw [inner_collarGramOp]
  exact norm_sq_le_graphPullbackMetric_self f' v

/-- **Upper Gram bound (curved ≤ (1+‖Df‖²)·flat).**  The induced Gram quadratic form is dominated by
`(1 + ‖Df‖²)` times the flat squared norm. -/
theorem inner_collarGramOp_self_upper (f' : E →L[ℝ] ℝ) (v : E) :
    ⟪collarGramOp f' v, v⟫_ℝ ≤ (1 + ‖f'‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [inner_collarGramOp, graphPullbackMetric_apply, real_inner_self_eq_norm_sq]
  have h : f' v * f' v ≤ ‖f'‖ ^ 2 * ‖v‖ ^ 2 := by
    have hle : |f' v| ≤ ‖f'‖ * ‖v‖ := f'.le_opNorm v
    have := mul_le_mul hle hle (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this
    nlinarith [this]
  nlinarith [h]

/-! ### The Sherman–Morrison inverse Gram operator -/

/-- The explicit Sherman–Morrison inverse of the induced Gram operator:
`G⁻¹ ξ = ξ - (Df(ξ) / (1 + ‖Df‖²)) • ∇f`. -/
def collarGramInv (f' : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 / (1 + ‖f'‖ ^ 2)) • f'.smulRight (collarGradient f')

@[simp] theorem collarGramInv_apply (f' : E →L[ℝ] ℝ) (ξ : E) :
    collarGramInv f' ξ = ξ - (f' ξ / (1 + ‖f'‖ ^ 2)) • collarGradient f' := by
  simp only [collarGramInv, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  rw [one_div, ← div_eq_inv_mul]

theorem one_add_normSq_pos (f' : E →L[ℝ] ℝ) : (0 : ℝ) < 1 + ‖f'‖ ^ 2 := by positivity

/-- **The inverse is a genuine right inverse:** `G (G⁻¹ ξ) = ξ`.  This certifies that
`collarGramInv` really is the inverse Gram operator (Sherman–Morrison), so the inverse-Gram
quadratic form below is meaningful and not a fabrication. -/
theorem collarGramOp_collarGramInv (f' : E →L[ℝ] ℝ) (ξ : E) :
    collarGramOp f' (collarGramInv f' ξ) = ξ := by
  have hne : (1 + ‖f'‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt (one_add_normSq_pos f')
  rw [collarGramInv_apply, collarGramOp_apply, map_sub, map_smul, apply_collarGradient,
    smul_eq_mul, sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
  have hcoef : -(f' ξ / (1 + ‖f'‖ ^ 2)) +
      (f' ξ - f' ξ / (1 + ‖f'‖ ^ 2) * ‖f'‖ ^ 2) = 0 := by
    field_simp
    ring
  rw [hcoef, zero_smul, add_zero]

/-- **The inverse is also a left inverse:** `G⁻¹ (G v) = v`. -/
theorem collarGramInv_collarGramOp (f' : E →L[ℝ] ℝ) (v : E) :
    collarGramInv f' (collarGramOp f' v) = v := by
  have hne : (1 + ‖f'‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt (one_add_normSq_pos f')
  rw [collarGramOp_apply, collarGramInv_apply, map_add, map_smul, apply_collarGradient,
    smul_eq_mul, sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
  have hcoef : f' v + -((f' v + f' v * ‖f'‖ ^ 2) / (1 + ‖f'‖ ^ 2)) = 0 := by
    field_simp
    ring
  rw [hcoef, zero_smul, add_zero]

/-- The inverse-Gram quadratic form (the contraction used to measure gradient/cotangent energy):
`⟪G⁻¹ ξ, ξ⟫ = ‖ξ‖² - Df(ξ)² / (1 + ‖Df‖²)`. -/
theorem inner_collarGramInv_self (f' : E →L[ℝ] ℝ) (ξ : E) :
    ⟪collarGramInv f' ξ, ξ⟫_ℝ = ‖ξ‖ ^ 2 - (f' ξ) ^ 2 / (1 + ‖f'‖ ^ 2) := by
  rw [collarGramInv_apply, inner_sub_left, real_inner_smul_left, inner_collarGradient,
    real_inner_self_eq_norm_sq]
  ring

/-- **Upper inverse-Gram bound (inverse-curved ≤ flat).** -/
theorem inner_collarGramInv_self_upper (f' : E →L[ℝ] ℝ) (ξ : E) :
    ⟪collarGramInv f' ξ, ξ⟫_ℝ ≤ ‖ξ‖ ^ 2 := by
  rw [inner_collarGramInv_self]
  have : (0 : ℝ) ≤ (f' ξ) ^ 2 / (1 + ‖f'‖ ^ 2) := by positivity
  linarith

/-- **Lower inverse-Gram bound ((1+‖Df‖²)⁻¹·flat ≤ inverse-curved).**  Together with the upper bound
this is the reciprocal two-sided comparison of the inverse metric with the flat metric. -/
theorem inner_collarGramInv_self_lower (f' : E →L[ℝ] ℝ) (ξ : E) :
    (1 + ‖f'‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪collarGramInv f' ξ, ξ⟫_ℝ := by
  rw [inner_collarGramInv_self]
  have hpos := one_add_normSq_pos f'
  have hbound : (f' ξ) ^ 2 ≤ ‖f'‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have hle : |f' ξ| ≤ ‖f'‖ * ‖ξ‖ := f'.le_opNorm ξ
    have := mul_le_mul hle hle (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this
    nlinarith [this]
  rw [inv_mul_eq_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hpos]
  nlinarith [hbound]

/-! ### The metric determinant (area Jacobian) -/

/-- Parseval on the fixed orthonormal base frame: the squared coordinate slopes sum to `‖Df‖²`. -/
theorem sum_sq_apply_orthonormal (f' : GraphBase →L[ℝ] ℝ) :
    (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (f' (polarCoordinateOrthonormalBasis 1)) ^ 2 = ‖f'‖ ^ 2 := by
  have hp := OrthonormalBasis.sum_sq_inner_right polarCoordinateOrthonormalBasis
    (collarGradient f')
  rw [Fin.sum_univ_two, norm_collarGradient] at hp
  have hbi : ∀ i, ⟪polarCoordinateOrthonormalBasis i, collarGradient f'⟫_ℝ =
      f' (polarCoordinateOrthonormalBasis i) := by
    intro i; rw [real_inner_comm, inner_collarGradient]
  simp only [hbi] at hp
  linarith [hp]

/-- **The metric determinant is exactly `1 + ‖Df‖²`** in the fixed Cartesian orthonormal frame.
This is the pointwise area Jacobian (`√det`) of the graph immersion. -/
theorem collarGramDet_eq (f' : GraphBase →L[ℝ] ℝ) :
    (LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm f')).det = 1 + ‖f'‖ ^ 2 := by
  rw [graphPullbackBilinForm_toMatrix_det_cartesian]
  have := sum_sq_apply_orthonormal f'
  linarith

/-- The area Jacobian is at least `1` (the flat area). -/
theorem one_le_collarGramDet (f' : GraphBase →L[ℝ] ℝ) :
    1 ≤ (LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm f')).det := by
  rw [collarGramDet_eq]; nlinarith [sq_nonneg ‖f'‖]

/-- The area Jacobian is at most `1 + L²` on a collar with gradient bound `L`. -/
theorem collarGramDet_le {f' : GraphBase →L[ℝ] ℝ} {L : ℝ} (hL : ‖f'‖ ≤ L) :
    (LinearMap.BilinForm.toMatrix polarCoordinateOrthonormalBasis.toBasis
      (graphPullbackBilinForm f')).det ≤ 1 + L ^ 2 := by
  rw [collarGramDet_eq]
  have : ‖f'‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg f', hL]
  linarith

/-! ### The concrete boundary collar and its energy comparison -/

/-- The concrete boundary collar: the annular neighbourhood `{ R < ‖x‖ < R + δ }` of the boundary
circle `‖x‖ = R` inside the exterior base.  This is a genuine, non-degenerate open set (nonempty for
`0 ≤ R`, `0 < δ`), not an endpoint-shaped or vacuous carrier. -/
def boundaryCollar (R δ : ℝ) : Set GraphBase := {x | R < ‖x‖ ∧ ‖x‖ < R + δ}

/-- The collar is genuinely nonempty. -/
theorem boundaryCollar_nonempty {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    (boundaryCollar R δ).Nonempty := by
  have hnorm : ‖((WithLp.equiv 2 (ℝ × ℝ)).symm (R + δ / 2, 0) : GraphBase)‖ = R + δ / 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R + δ / 2)]
  refine ⟨(WithLp.equiv 2 (ℝ × ℝ)).symm (R + δ / 2, 0), ?_, ?_⟩ <;> · rw [hnorm]; linarith

/-- The flat height `f = 0` satisfies the collar gradient bound with `L = 0`: the gradient-bound
hypothesis below is satisfiable, hence not vacuous. -/
theorem flat_satisfies_gradient_bound (R δ : ℝ) :
    ∀ x ∈ boundaryCollar R δ, ‖fderiv ℝ (fun _ : GraphBase ↦ (0 : ℝ)) x‖ ≤ 0 := by
  intro x _; simp

/-- **Forward energy equivalence on the collar.**  For any tangent direction `v`, the induced graph
metric quadratic form at a collar point is sandwiched between the flat squared norm and `(1 + L²)`
times it.  This is the two-sided "energies equivalent up to constants" statement for the tangent
metric. -/
theorem graphEnergy_equiv_flat_on_collar {f : GraphBase → ℝ} {R δ L : ℝ}
    (hL : ∀ x ∈ boundaryCollar R δ, ‖fderiv ℝ f x‖ ≤ L)
    {x : GraphBase} (hx : x ∈ boundaryCollar R δ) (v : GraphBase) :
    ‖v‖ ^ 2 ≤ graphPullbackMetric (fderiv ℝ f x) v v ∧
      graphPullbackMetric (fderiv ℝ f x) v v ≤ (1 + L ^ 2) * ‖v‖ ^ 2 := by
  have hb := hL x hx
  refine ⟨norm_sq_le_graphPullbackMetric_self _ _, ?_⟩
  calc graphPullbackMetric (fderiv ℝ f x) v v
      = ⟪collarGramOp (fderiv ℝ f x) v, v⟫_ℝ := (inner_collarGramOp _ _ _).symm
    _ ≤ (1 + ‖fderiv ℝ f x‖ ^ 2) * ‖v‖ ^ 2 := inner_collarGramOp_self_upper _ _
    _ ≤ (1 + L ^ 2) * ‖v‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have : ‖fderiv ℝ f x‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (fderiv ℝ f x), hb]
          linarith

/-- **Inverse energy equivalence on the collar.**  The inverse-Gram quadratic form (used to measure
gradient/cotangent energy) at a collar point is sandwiched between `(1 + L²)⁻¹` times the flat
squared norm and the flat squared norm.  This is the reciprocal two-sided comparison — the
inverse-Gram half of the deliverable. -/
theorem graphInverseEnergy_equiv_flat_on_collar {f : GraphBase → ℝ} {R δ L : ℝ}
    (hL : ∀ x ∈ boundaryCollar R δ, ‖fderiv ℝ f x‖ ≤ L)
    {x : GraphBase} (hx : x ∈ boundaryCollar R δ) (ξ : GraphBase) :
    (1 + L ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪collarGramInv (fderiv ℝ f x) ξ, ξ⟫_ℝ ∧
      ⟪collarGramInv (fderiv ℝ f x) ξ, ξ⟫_ℝ ≤ ‖ξ‖ ^ 2 := by
  have hb := hL x hx
  refine ⟨?_, inner_collarGramInv_self_upper _ _⟩
  have hmono : (1 + L ^ 2)⁻¹ ≤ (1 + ‖fderiv ℝ f x‖ ^ 2)⁻¹ := by
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (one_add_normSq_pos _)
    nlinarith [norm_nonneg (fderiv ℝ f x), hb]
  calc (1 + L ^ 2)⁻¹ * ‖ξ‖ ^ 2
      ≤ (1 + ‖fderiv ℝ f x‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmono (sq_nonneg _)
    _ ≤ ⟪collarGramInv (fderiv ℝ f x) ξ, ξ⟫_ℝ := inner_collarGramInv_self_lower _ _

/-! ### Connection to the concrete exterior graph immersion

The graph pullback metric above is not an ad-hoc form: it is exactly the first fundamental form of
the concrete `C2Immersion` `exteriorGraphC2Immersion` supplied in
`SteklovLean.ExteriorGraphImmersionWitness`, read through the identity chart of the base.  The next
bridge lemma isolates the isometry step, and the theorem after it identifies the immersion's induced
metric with `graphPullbackMetric`. -/

open SteklovLean.ImmersionInducedMetric SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.RegularEndSmoothParametrization

/-- The transported graph differential is an isometric embedding of the graph Gram form: the ambient
Euclidean inner product of two transported tangent vectors is the graph pullback metric. -/
theorem inner_transportedGraphDifferential (f' : GraphBase →L[ℝ] ℝ) (v w : GraphBase) :
    ⟪transportedGraphDifferential f' v, transportedGraphDifferential f' w⟫_ℝ
      = graphPullbackMetric f' v w := by
  unfold transportedGraphDifferential graphPullbackMetric
  simp only [ContinuousLinearMap.comp_apply]
  change ⟪graphAmbientAmbient3LinearIsometryEquiv (graphDifferential f' v),
      graphAmbientAmbient3LinearIsometryEquiv (graphDifferential f' w)⟫_ℝ = _
  rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]

/-- The ambient differential of the concrete exterior graph immersion is the transported graph
differential composed with the base tangent identification (this is just
`mvfderiv_positiveExteriorGraphAmbient3` read through `ambientDifferential`). -/
theorem ambientDifferential_exteriorGraph {R : ℝ} {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    ambientDifferential (exteriorGraphC2Immersion hf) x
      = (transportedGraphDifferential (fderiv ℝ f x.1)).comp
          ((tangentToPositiveExteriorGraphBase x.1).comp
            (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
              (Subtype.val : positiveExteriorBase R → GraphBase) x)) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  unfold ambientDifferential
  exact mvfderiv_positiveExteriorGraphAmbient3 (hf.of_le (by norm_num)) x

/-- **The concrete immersion's induced chart metric IS the graph pullback metric.**  For the
concrete exterior graph immersion `exteriorGraphC2Immersion hf`, the first fundamental form at a base
point `x` equals the graph pullback metric `graphPullbackMetric (Df x)` evaluated on the base
tangent images of the directions.  This certifies that the collar chart metric compared above is the
genuine induced metric of the concrete immersion, not a fabricated form. -/
theorem firstFundamentalForm_exteriorGraph {R : ℝ} {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f)
    (x : positiveExteriorBase R)
    (v w : letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
      TangentSpace positiveExteriorGraphModel x) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    firstFundamentalForm (exteriorGraphC2Immersion hf) x v w
      = graphPullbackMetric (fderiv ℝ f x.1)
          ((tangentToPositiveExteriorGraphBase x.1).comp
            (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
              (Subtype.val : positiveExteriorBase R → GraphBase) x) v)
          ((tangentToPositiveExteriorGraphBase x.1).comp
            (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
              (Subtype.val : positiveExteriorBase R → GraphBase) x) w) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  unfold firstFundamentalForm
  rw [ambientDifferential_exteriorGraph hf]
  simp only [ContinuousLinearMap.comp_apply]
  exact inner_transportedGraphDifferential _ _ _

end SteklovLean.CurvedCollarGeometry

section AxiomCheck

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGradient

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGradient

/-- info: 'SteklovLean.CurvedCollarGeometry.norm_collarGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.norm_collarGradient

/-- info: 'SteklovLean.CurvedCollarGeometry.apply_collarGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.apply_collarGradient

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramOp

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramOp_apply

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramOp

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramOp_self_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramOp_self_lower

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramOp_self_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramOp_self_upper

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramInv

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramInv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramInv_apply

/-- info: 'SteklovLean.CurvedCollarGeometry.one_add_normSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.one_add_normSq_pos

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramOp_collarGramInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramOp_collarGramInv

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramInv_collarGramOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramInv_collarGramOp

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self_upper

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_collarGramInv_self_lower

/-- info: 'SteklovLean.CurvedCollarGeometry.sum_sq_apply_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.sum_sq_apply_orthonormal

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramDet_eq

/-- info: 'SteklovLean.CurvedCollarGeometry.one_le_collarGramDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.one_le_collarGramDet

/-- info: 'SteklovLean.CurvedCollarGeometry.collarGramDet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.collarGramDet_le

/-- info: 'SteklovLean.CurvedCollarGeometry.boundaryCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.boundaryCollar

/-- info: 'SteklovLean.CurvedCollarGeometry.boundaryCollar_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.boundaryCollar_nonempty

/-- info: 'SteklovLean.CurvedCollarGeometry.flat_satisfies_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.flat_satisfies_gradient_bound

/-- info: 'SteklovLean.CurvedCollarGeometry.graphEnergy_equiv_flat_on_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.graphEnergy_equiv_flat_on_collar

/-- info: 'SteklovLean.CurvedCollarGeometry.graphInverseEnergy_equiv_flat_on_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.graphInverseEnergy_equiv_flat_on_collar

/-- info: 'SteklovLean.CurvedCollarGeometry.inner_transportedGraphDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.inner_transportedGraphDifferential

/-- info: 'SteklovLean.CurvedCollarGeometry.ambientDifferential_exteriorGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.ambientDifferential_exteriorGraph

/-- info: 'SteklovLean.CurvedCollarGeometry.firstFundamentalForm_exteriorGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CurvedCollarGeometry.firstFundamentalForm_exteriorGraph

end AxiomCheck
