module

public import SteklovLean.WeakCompactLinearExpression
public import SteklovLean.WeakCutoffDomainExtension

@[expose] public section

/-!
# Compact Leibniz expressions localized relative to a larger domain

At a physical boundary a cutoff is allowed to meet the boundary itself.
Only the part of its support lying in the open upper half-plane must stay in
the smaller PDE domain.  This file gives the arbitrary-order product-rule
engine with exactly that relative support condition.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace SteklovLean.WeakCompactLinearExpressionWithin

open WeakDeriv WeakCutoffDomainExtension
open WeakCompactLinearExpression
open WeakCompactLinearExpression.CompactLinearExpr

set_option autoImplicit false

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every coefficient is smooth and compact, and its support inside the
larger test domain `U` lies in the smaller weak-jet domain `V`. -/
def CoefficientsLocalizedWithin (V U : Set E) : CompactLinearExpr E ι → Prop
  | .term coefficient _ =>
      ContDiff ℝ ∞ coefficient ∧ HasCompactSupport coefficient ∧
        tsupport coefficient ∩ U ⊆ V
  | .add left right =>
      CoefficientsLocalizedWithin V U left ∧
        CoefficientsLocalizedWithin V U right

theorem coefficientsLocalizedWithin_directionalDerivative
    {V U : Set E} {expression : CompactLinearExpr E ι}
    (h : CoefficientsLocalizedWithin V U expression)
    (next : ι → ι) (v : E) :
    CoefficientsLocalizedWithin V U
      (directionalDerivative next v expression) := by
  induction expression with
  | term coefficient atom =>
      refine ⟨h, ?_⟩
      refine ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const,
        h.2.1.fderiv_apply ℝ v, ?_⟩
      exact fun x hx ↦ h.2.2
        ⟨EuclideanClosable.tsupport_fderiv_apply_subset v hx.1, hx.2⟩
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩

theorem coefficientsLocalizedWithin_iteratedDirectionalDerivative
    {V U : Set E} {expression : CompactLinearExpr E ι}
    (h : CoefficientsLocalizedWithin V U expression)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (directions : List (Fin 2)) :
    CoefficientsLocalizedWithin V U
      (iteratedDirectionalDerivative next w directions expression) := by
  induction directions generalizing expression with
  | nil => exact h
  | cons q directions ih =>
      exact ih (coefficientsLocalizedWithin_directionalDerivative h (next q) (w q))

/-- Evaluation and formal differentiation agree weakly on the larger
domain when each occurring atom has its weak derivative on the smaller one. -/
theorem weak_eval_directionalDerivative
    {V U : Set E} (atomValue : ι → E → ℝ)
    (next : ι → ι) (v : E) (expression : CompactLinearExpr E ι)
    (hcoeff : CoefficientsLocalizedWithin V U expression)
    (hatoms : AtomsHaveWeakDerivative μ V atomValue next v expression) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval atomValue expression)
      (eval atomValue (directionalDerivative next v expression)) v U := by
  induction expression with
  | term coefficient atom =>
      have H := weakLine_mul_on_of_support_locallyL2 hatoms
        hcoeff.1 hcoeff.2.1 hcoeff.2.2
      apply H.congr_on
      · intro _ _; rfl
      · intro x _
        simp only [eval, directionalDerivative]
        ring
  | add left right ihLeft ihRight =>
      exact (ihLeft hcoeff.1 hatoms.1).add (ihRight hcoeff.2 hatoms.2)

/-- A finite compact-coefficient expression is `L²` for any measure finite
on compact sets as soon as every atom occurring in it is `L²`.  This norm
statement is independent of the domain used for the weak identities. -/
theorem eval_memLp
    {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ]
    {V U : Set E} (atomValue : ι → E → ℝ)
    (expression : CompactLinearExpr E ι)
    (hcoeff : CoefficientsLocalizedWithin V U expression)
    (hatoms : AtomsSatisfy (fun atom ↦ MemLp (atomValue atom) 2 ρ) expression) :
    MemLp (eval atomValue expression) 2 ρ := by
  induction expression with
  | term coefficient atom =>
      have hc : MemLp coefficient (⊤ : ℝ≥0∞) ρ :=
        hcoeff.1.continuous.memLp_top_of_hasCompactSupport hcoeff.2.1 ρ
      exact hc.fun_mul (r := 2) hatoms
  | add left right ihLeft ihRight =>
      exact (ihLeft hcoeff.1 hatoms.1).add (ihRight hcoeff.2 hatoms.2)

/-- Evaluation vanishes off any closed support carrier containing every
coefficient support. -/
theorem eval_eq_zero_of_not_mem
    {K : Set E} {expression : CompactLinearExpr E ι}
    {atomValue : ι → E → ℝ}
    (hcoeff : CoefficientsLocalized K expression) {x : E} (hx : x ∉ K) :
    eval atomValue expression x = 0 := by
  induction expression with
  | term coefficient atom =>
      have hxt : x ∉ tsupport coefficient := fun h ↦ hx (hcoeff.2.2 h)
      simp only [eval, image_eq_zero_of_notMem_tsupport hxt, zero_mul]
  | add left right ihLeft ihRight =>
      simp only [eval, ihLeft hcoeff.1, ihRight hcoeff.2, add_zero]

theorem coefficientsLocalizedWithin_cutoffJetExpression
    {V U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψVU : tsupport ψ ∩ U ⊆ V)
    (w : Fin 2 → E) (directions : List (Fin 2)) :
    CoefficientsLocalizedWithin V U (cutoffJetExpression ψ w directions) := by
  exact coefficientsLocalizedWithin_iteratedDirectionalDerivative
    (expression := .term ψ []) ⟨hψ, hψc, hψVU⟩
      (fun q atomDirections ↦ q :: atomDirections) w directions

/-- Arbitrary-order relative localization of a finite weak jet. -/
theorem weak_cutoffJetExpression_step
    {V U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψVU : tsupport ψ ∩ U ⊆ V)
    (jet : List (Fin 2) → E → ℝ) (w : Fin 2 → E)
    (directions : List (Fin 2)) (q : Fin 2)
    (hjet : ∀ atomDirections, atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) V) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval jet (cutoffJetExpression ψ w directions))
      (eval jet (cutoffJetExpression ψ w (directions ++ [q]))) (w q) U := by
  rw [← directionalDerivative_cutoffJetExpression]
  apply weak_eval_directionalDerivative jet
    (fun atomDirections ↦ q :: atomDirections) (w q)
      (cutoffJetExpression ψ w directions)
      (coefficientsLocalizedWithin_cutoffJetExpression
        ψ hψ hψc hψVU w directions)
  apply atomsHaveWeakDerivative_of_atomsSatisfy
  exact (atomsSatisfy_cutoffJetExpression_order ψ w directions).mono
    (fun atomDirections h ↦ hjet atomDirections h)

end SteklovLean.WeakCompactLinearExpressionWithin

section AxiomCheck

/-- info: 'SteklovLean.WeakCompactLinearExpressionWithin.weak_cutoffJetExpression_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactLinearExpressionWithin.weak_cutoffJetExpression_step

end AxiomCheck
