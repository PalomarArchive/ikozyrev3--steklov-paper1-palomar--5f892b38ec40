module

public import SteklovLean.VariableEllipticSourceExpression

@[expose] public section

/-!
# Transport of recursive source expressions through a linear equivalence

The recursive source syntax contains ordinary Fréchet derivatives of its
scalar coefficients.  This file records, at arbitrary finite order, that the
syntax commutes on an open set with a linear coordinate equivalence carrying
the chosen coordinate directions to one another.
-/

noncomputable section

open Set Filter
open scoped ContDiff

namespace SteklovLean.VariableEllipticSourceExpressionTransport

open VariableEllipticDifferentiatedWeakEquation
open VariableEllipticSourceExpression
open WeakSmoothLinearExpression

set_option autoImplicit false

variable {E F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Iterated ordinary derivatives along a fixed two-direction frame.  The
newest derivative is stored at the head of the word. -/
def directionalJet (w : Fin 2 → E) (u : E → ℝ) :
    List (Fin 2) → E → ℝ
  | [] => u
  | q :: directions =>
      fun x ↦ fderiv ℝ (directionalJet w u directions) x (w q)

theorem directionalJet_append (w : Fin 2 → E) (u : E → ℝ)
    (derivatives base : List (Fin 2)) :
    directionalJet w (directionalJet w u base) derivatives =
      directionalJet w u (derivatives ++ base) := by
  induction derivatives with
  | nil => rfl
  | cons q derivatives ih =>
      simp only [directionalJet, List.cons_append]
      rw [ih]

theorem directionalJet_contDiffOn {w : Fin 2 → E} {u : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (directions : List (Fin 2)) :
    ContDiffOn ℝ ∞ (directionalJet w u directions) U := by
  induction directions with
  | nil => exact hu
  | cons q directions ih =>
      exact ((ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
        contDiffOn_const)

/-- All finite coefficient jets agree after transport on the indicated open
target set. -/
def CoeffRelated (L : E ≃L[ℝ] F) (U : Set F)
    (wE : Fin 2 → E) (wF : Fin 2 → F)
    (uE : E → ℝ) (uF : F → ℝ) : Prop :=
  ∀ directions x, L x ∈ U →
    directionalJet wE uE directions x =
      directionalJet wF uF directions (L x)

theorem coeffRelated_const (L : E ≃L[ℝ] F) (U : Set F)
    (wE : Fin 2 → E) (wF : Fin 2 → F) (c : ℝ) :
    CoeffRelated L U wE wF (fun _ ↦ c) (fun _ ↦ c) := by
  have hconstE (directions : List (Fin 2)) :
      directionalJet wE (fun _ ↦ c) directions =
        if directions = [] then (fun _ ↦ c) else (fun _ ↦ 0) := by
    induction directions with
    | nil => simp [directionalJet]
    | cons q directions ih =>
        simp only [directionalJet, List.cons_ne_nil, ↓reduceIte]
        rw [ih]
        split_ifs <;> simp
  have hconstF (directions : List (Fin 2)) :
      directionalJet wF (fun _ ↦ c) directions =
        if directions = [] then (fun _ ↦ c) else (fun _ ↦ 0) := by
    induction directions with
    | nil => simp [directionalJet]
    | cons q directions ih =>
        simp only [directionalJet, List.cons_ne_nil, ↓reduceIte]
        rw [ih]
        split_ifs <;> simp
  intro directions x hx
  rw [hconstE, hconstF]
  split_ifs <;> rfl

theorem CoeffRelated.derivative {L : E ≃L[ℝ] F} {U : Set F}
    {wE : Fin 2 → E} {wF : Fin 2 → F} {uE : E → ℝ} {uF : F → ℝ}
    (h : CoeffRelated L U wE wF uE uF) (q : Fin 2) :
    CoeffRelated L U wE wF
      (fun x ↦ fderiv ℝ uE x (wE q))
      (fun x ↦ fderiv ℝ uF x (wF q)) := by
  intro directions x hx
  change directionalJet wE (directionalJet wE uE [q]) directions x =
    directionalJet wF (directionalJet wF uF [q]) directions (L x)
  rw [directionalJet_append, directionalJet_append]
  exact h (directions ++ [q]) x hx

/-- Structural transport relation for smooth linear expressions.  Coefficient
nodes retain equality of every finite jet, so formal differentiation
preserves the relation. -/
inductive ExprRelated (L : E ≃L[ℝ] F) (U : Set F)
    (wE : Fin 2 → E) (wF : Fin 2 → F) :
    SmoothLinearExpr E ι → SmoothLinearExpr F ι → Prop
  | atom (i : ι) : ExprRelated L U wE wF (.atom i) (.atom i)
  | add {leftE rightE : SmoothLinearExpr E ι}
      {leftF rightF : SmoothLinearExpr F ι}
      (hl : ExprRelated L U wE wF leftE leftF)
      (hr : ExprRelated L U wE wF rightE rightF) :
      ExprRelated L U wE wF (.add leftE rightE) (.add leftF rightF)
  | smul {uE : E → ℝ} {uF : F → ℝ}
      {bodyE : SmoothLinearExpr E ι} {bodyF : SmoothLinearExpr F ι}
      (hu : CoeffRelated L U wE wF uE uF)
      (hb : ExprRelated L U wE wF bodyE bodyF) :
      ExprRelated L U wE wF (.smul uE bodyE) (.smul uF bodyF)

theorem ExprRelated.directionalDerivative
    {L : E ≃L[ℝ] F} {U : Set F} {wE : Fin 2 → E} {wF : Fin 2 → F}
    {next : ι → ι} {expressionE : SmoothLinearExpr E ι}
    {expressionF : SmoothLinearExpr F ι}
    (h : ExprRelated L U wE wF expressionE expressionF) (q : Fin 2) :
    ExprRelated L U wE wF
      (SmoothLinearExpr.directionalDerivative next (wE q) expressionE)
      (SmoothLinearExpr.directionalDerivative next (wF q) expressionF) := by
  induction h with
  | atom i => exact .atom _
  | add hl hr ihl ihr => exact .add ihl ihr
  | smul hu hb ihb =>
      exact .add (.smul hu ihb) (.smul (hu.derivative q) hb)

theorem ExprRelated.eval_eq
    {L : E ≃L[ℝ] F} {U : Set F} {wE : Fin 2 → E} {wF : Fin 2 → F}
    {expressionE : SmoothLinearExpr E ι}
    {expressionF : SmoothLinearExpr F ι}
    (h : ExprRelated L U wE wF expressionE expressionF)
    (atomE : ι → E → ℝ) (atomF : ι → F → ℝ)
    (hatom : ∀ i x, atomE i x = atomF i (L x))
    {x : E} (hx : L x ∈ U) :
    SmoothLinearExpr.eval atomE expressionE x =
      SmoothLinearExpr.eval atomF expressionF (L x) := by
  induction h with
  | atom i => exact hatom i x
  | add hl hr ihl ihr => simp only [SmoothLinearExpr.eval, ihl, ihr]
  | smul hu hb ihb =>
      simpa only [SmoothLinearExpr.eval, directionalJet] using
        congrArg₂ (fun a b : ℝ ↦ a * b) (hu [] x hx) ihb

theorem ExprRelated.sumFinTwo
    {L : E ≃L[ℝ] F} {U : Set F} {wE : Fin 2 → E} {wF : Fin 2 → F}
    {termE : Fin 2 → SourceExpr (E := E)}
    {termF : Fin 2 → SourceExpr (E := F)}
    (h : ∀ i, ExprRelated L U wE wF (termE i) (termF i)) :
    ExprRelated L U wE wF (sumFinTwo termE) (sumFinTwo termF) :=
  .add (h 0) (h 1)

theorem sourceCorrection_related
    (L : E ≃L[ℝ] F) (U : Set F) (wE : Fin 2 → E) (wF : Fin 2 → F)
    (aE : Fin 2 → Fin 2 → E → ℝ)
    (aF : Fin 2 → Fin 2 → F → ℝ)
    (ha : ∀ i j, CoeffRelated L U wE wF (aE i j) (aF i j))
    (directions : List (Fin 2)) (q : Fin 2) :
    ExprRelated L U wE wF
      (sourceCorrection wE aE directions q)
      (sourceCorrection wF aF directions q) := by
  apply ExprRelated.smul (coeffRelated_const L U wE wF (-1))
  apply ExprRelated.sumFinTwo
  intro i
  apply ExprRelated.sumFinTwo
  intro j
  exact ExprRelated.add
    (ExprRelated.smul ((ha i j).derivative q) (ExprRelated.atom _))
    (ExprRelated.smul (((ha i j).derivative q).derivative i)
      (ExprRelated.atom _))

/-- Recursive equation sources commute with any coordinate equivalence whose
coefficient jets and distinguished directions correspond. -/
theorem equationSource_related
    (L : E ≃L[ℝ] F) (U : Set F) (wE : Fin 2 → E) (wF : Fin 2 → F)
    (aE : Fin 2 → Fin 2 → E → ℝ)
    (aF : Fin 2 → Fin 2 → F → ℝ)
    (ha : ∀ i j, CoeffRelated L U wE wF (aE i j) (aF i j))
    (directions : List (Fin 2)) :
    ExprRelated L U wE wF
      (equationSource wE aE directions)
      (equationSource wF aF directions) := by
  induction directions with
  | nil => exact .atom _
  | cons q directions ih =>
      exact .add (ih.directionalDerivative q)
        (.smul (coeffRelated_const L U wE wF (-1))
          (sourceCorrection_related L U wE wF aE aF ha directions q))

/-- Pulling back a one-sided smooth coefficient through a linear equivalence
identifies every finite directional jet on the open target domain. -/
theorem coeffRelated_comp
    (L : E ≃L[ℝ] F) {U : Set F} (hU : IsOpen U)
    (wE : Fin 2 → E) (wF : Fin 2 → F)
    (hw : ∀ q, L (wE q) = wF q) {u : F → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) :
    CoeffRelated L U wE wF (u ∘ L) u := by
  intro directions
  induction directions with
  | nil => intro x hx; rfl
  | cons q directions ih =>
      intro x hx
      have he : Filter.EventuallyEq (nhds x)
          (directionalJet wE (u ∘ L) directions)
          (directionalJet wF u directions ∘ L) := by
        have hopen : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact ih y hy
      change fderiv ℝ (directionalJet wE (u ∘ L) directions) x (wE q) =
        fderiv ℝ (directionalJet wF u directions) (L x) (wF q)
      rw [he.fderiv_eq]
      have hsmooth := directionalJet_contDiffOn (w := wF) hU hu directions
      have hd : DifferentiableAt ℝ (directionalJet wF u directions) (L x) :=
        (hsmooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      rw [fderiv_comp x hd L.differentiableAt]
      rw [L.fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (directionalJet wF u directions) (L x)
          (L (wE q)) = _
      rw [hw]

end SteklovLean.VariableEllipticSourceExpressionTransport

section AxiomCheck

/-- info: 'SteklovLean.VariableEllipticSourceExpressionTransport.equationSource_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpressionTransport.equationSource_related

end AxiomCheck
