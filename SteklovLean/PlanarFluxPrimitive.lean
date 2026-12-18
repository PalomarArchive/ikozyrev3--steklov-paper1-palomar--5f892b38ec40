module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-! # A primitive of a divergence-free planar flux

An arbitrary two-dimensional basis fixes the rotation convention. On a convex
open domain, a C1 flux with zero ordinary divergence has a C2 scalar primitive
of the rotated covector. No primitive or regularity of that primitive is an input.
-/

noncomputable section
open Set Module
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarFluxPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)

/-- The orientation convention is `(-V₁,V₀)` in the dual of the given basis. -/
def rotatedForm (V : Fin 2 → E → ℝ) (z : E) : E →L[ℝ] ℝ :=
  -(V 1 z) • (b.coord 0).toContinuousLinearMap +
    V 0 z • (b.coord 1).toContinuousLinearMap

/-- The rotation retains the exact two original flux coefficients. -/
theorem rotatedForm_apply (V : Fin 2 → E → ℝ) (z v : E) :
    rotatedForm b V z v = -(V 1 z) * b.repr v 0 + V 0 z * b.repr v 1 := by
  rfl

/-- C1 regularity of the original coefficients gives C1 of the rotated form. -/
theorem contDiffOn_rotatedForm {V : Fin 2 → E → ℝ} {U : Set E}
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) :
    ContDiffOn ℝ 1 (rotatedForm b V) U :=
  ((hV 1).neg.smul contDiffOn_const).add ((hV 0).smul contDiffOn_const)

private theorem derivative_apply {V : Fin 2 → E → ℝ} {z : E}
    (hV : ∀ i, DifferentiableAt ℝ (V i) z) (v w : E) :
    fderiv ℝ (rotatedForm b V) z v w =
      -(fderiv ℝ (V 1) z v) * b.repr w 0 + fderiv ℝ (V 0) z v * b.repr w 1 := by
  have hd := ((hV 1).hasFDerivAt.neg.smul_const (b.coord 0).toContinuousLinearMap).add
    ((hV 0).hasFDerivAt.smul_const (b.coord 1).toContinuousLinearMap)
  have he := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ ↦ A v w) hd.fderiv
  dsimp only [Pi.add_apply, Pi.neg_apply] at he
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    smul_eq_mul] at he
  exact he

/-- In dimension two the divergence equation is precisely closedness of the
rotated one-form, including its orientation sign. -/
theorem fderiv_rotatedForm_symmetric {V : Fin 2 → E → ℝ} {z : E}
    (hV : ∀ i, DifferentiableAt ℝ (V i) z)
    (hdiv : (∑ i, fderiv ℝ (V i) z (b i)) = 0) (v w : E) :
    fderiv ℝ (rotatedForm b V) z v w = fderiv ℝ (rotatedForm b V) z w v := by
  have expand (i : Fin 2) (x : E) :
      fderiv ℝ (V i) z x =
        b.repr x 0 * fderiv ℝ (V i) z (b 0) +
          b.repr x 1 * fderiv ℝ (V i) z (b 1) := by
    calc
      _ = fderiv ℝ (V i) z (∑ j, b.repr x j • b j) :=
        congrArg (fderiv ℝ (V i) z) (b.sum_repr x).symm
      _ = _ := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, Fin.sum_univ_two]
  rw [derivative_apply b hV, derivative_apply b hV]
  rw [expand 1 v, expand 0 v, expand 1 w, expand 0 w]
  simp only [Fin.sum_univ_two] at hdiv
  linear_combination (b.repr v 0 * b.repr w 1 - b.repr w 0 * b.repr v 1) * hdiv

/-- A C2 primitive is constructed on every convex open domain carrying a
C1 divergence-free flux. Its ordinary derivative is the exact rotated form. -/
theorem exists_contDiffOn_primitive {V : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hconvex : Convex ℝ U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U)
    (hdiv : ∀ z ∈ U, (∑ i, fderiv ℝ (V i) z (b i)) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v U ∧
      ∀ z ∈ U, HasFDerivAt v (rotatedForm b V z) z := by
  have hω := contDiffOn_rotatedForm b hV
  obtain ⟨v, hv⟩ := hconvex.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hω.differentiableOn (by norm_num)) (fun z hz ↦
      fderiv_rotatedForm_symmetric b
        (fun i ↦ ((hV i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
        (hdiv z hz))
  refine ⟨v, ?_, hv⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun z hz ↦ (hv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hω.congr (fun z hz ↦ (hv z hz).fderiv)

end SteklovLean.PlanarFluxPrimitive

/-- info: 'SteklovLean.PlanarFluxPrimitive.rotatedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxPrimitive.rotatedForm

/-- info: 'SteklovLean.PlanarFluxPrimitive.rotatedForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxPrimitive.rotatedForm_apply

/-- info: 'SteklovLean.PlanarFluxPrimitive.contDiffOn_rotatedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxPrimitive.contDiffOn_rotatedForm

/-- info: 'SteklovLean.PlanarFluxPrimitive.fderiv_rotatedForm_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxPrimitive.fderiv_rotatedForm_symmetric

/-- info: 'SteklovLean.PlanarFluxPrimitive.exists_contDiffOn_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxPrimitive.exists_contDiffOn_primitive
