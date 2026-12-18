module

public import SteklovLean.WeakLocalCutoffGlobal
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-!
# Weak derivatives of smooth linear expressions

Repeatedly differentiating a linear divergence-form equation produces finite
linear combinations of weak-jet components with smooth scalar coefficients.
Writing a separate product-rule calculation at every Sobolev order obscures
the induction.  This file packages the calculation in a small expression
language.

`SmoothLinearExpr E ι` has atoms indexed by `ι`, addition, and multiplication
by an arbitrary scalar function on `E`.  `CoefficientsSmooth` records that all
such multipliers are smooth.  Given a direction-dependent successor operation
on atom indices, `directionalDerivative` differentiates the whole expression
by the formal Leibniz rule.  The main theorem
`hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative` proves that this
formal derivative is the genuine compact-local weak derivative.  Its iterated
form applies after any finite word of directions, which is the algebraic
engine needed by the arbitrary-order variable-coefficient bootstrap.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.WeakSmoothLinearExpression

open WeakDeriv

set_option autoImplicit false

/-- Finite linear expressions in indexed atoms with function-valued scalar
coefficients.  Smoothness of the coefficients is kept as a separate semantic
predicate, so the syntax contains no proof fields. -/
inductive SmoothLinearExpr (E : Type*) (ι : Type*) where
  | atom (i : ι)
  | add (left right : SmoothLinearExpr E ι)
  | smul (coefficient : E → ℝ) (body : SmoothLinearExpr E ι)

namespace SmoothLinearExpr

variable {E ι : Type*}

/-- Evaluate an expression after assigning a scalar function to every atom. -/
def eval (atomValue : ι → E → ℝ) : SmoothLinearExpr E ι → E → ℝ
  | atom i => atomValue i
  | add left right => fun x ↦ eval atomValue left x + eval atomValue right x
  | smul coefficient body => fun x ↦ coefficient x * eval atomValue body x

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every function-valued coefficient occurring in the expression is smooth. -/
def CoefficientsSmooth : SmoothLinearExpr E ι → Prop
  | atom _ => True
  | add left right => CoefficientsSmooth left ∧ CoefficientsSmooth right
  | smul coefficient body =>
      ContDiff ℝ ∞ coefficient ∧ CoefficientsSmooth body

/-- Every scalar coefficient is smooth on the indicated open working
domain.  This local predicate is used for geometric coefficients which have
no canonical smooth continuation across a boundary seam. -/
def CoefficientsContDiffOn (U : Set E) : SmoothLinearExpr E ι → Prop
  | atom _ => True
  | add left right =>
      CoefficientsContDiffOn U left ∧ CoefficientsContDiffOn U right
  | smul coefficient body =>
      ContDiffOn ℝ ∞ coefficient U ∧ CoefficientsContDiffOn U body

/-- Formal directional derivative.  `next` specifies the derivative atom for
each old atom; the other clauses are the linearity and Leibniz rules. -/
def directionalDerivative (next : ι → ι) (v : E) :
    SmoothLinearExpr E ι → SmoothLinearExpr E ι
  | atom i => atom (next i)
  | add left right =>
      add (directionalDerivative next v left)
        (directionalDerivative next v right)
  | smul coefficient body =>
      add (smul coefficient (directionalDerivative next v body))
        (smul (fun x ↦ fderiv ℝ coefficient x v) body)

/-- Apply formal derivatives along a finite ordered list of directions. -/
def iteratedDirectionalDerivative
    (next : Fin 2 → ι → ι) (w : Fin 2 → E) :
    List (Fin 2) → SmoothLinearExpr E ι → SmoothLinearExpr E ι
  | [], expression => expression
  | q :: qs, expression =>
      iteratedDirectionalDerivative next w qs
        (directionalDerivative (next q) (w q) expression)

theorem iteratedDirectionalDerivative_append
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (firstDirections secondDirections : List (Fin 2))
    (expression : SmoothLinearExpr E ι) :
    iteratedDirectionalDerivative next w (firstDirections ++ secondDirections)
        expression =
      iteratedDirectionalDerivative next w secondDirections
        (iteratedDirectionalDerivative next w firstDirections expression) := by
  induction firstDirections generalizing expression with
  | nil => rfl
  | cons q directions ih =>
      simp only [List.cons_append, iteratedDirectionalDerivative]
      exact ih (directionalDerivative (next q) (w q) expression)

theorem coefficientsSmooth_directionalDerivative
    {expression : SmoothLinearExpr E ι}
    (hexpression : CoefficientsSmooth expression) (next : ι → ι) (v : E) :
    CoefficientsSmooth (directionalDerivative next v expression) := by
  induction expression with
  | atom i => trivial
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft hexpression.1, ihRight hexpression.2⟩
  | smul coefficient body ih =>
      refine ⟨⟨hexpression.1, ih hexpression.2⟩, ⟨?_, hexpression.2⟩⟩
      exact (hexpression.1.fderiv_right (by simp)).clm_apply contDiff_const

theorem coefficientsSmooth_iteratedDirectionalDerivative
    {expression : SmoothLinearExpr E ι}
    (hexpression : CoefficientsSmooth expression)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E) (directions : List (Fin 2)) :
    CoefficientsSmooth
      (iteratedDirectionalDerivative next w directions expression) := by
  induction directions generalizing expression with
  | nil => exact hexpression
  | cons q qs ih =>
      exact ih (coefficientsSmooth_directionalDerivative hexpression (next q) (w q))

theorem coefficientsContDiffOn_directionalDerivative
    {U : Set E} (hU : IsOpen U) {expression : SmoothLinearExpr E ι}
    (hexpression : CoefficientsContDiffOn U expression)
    (next : ι → ι) (v : E) :
    CoefficientsContDiffOn U (directionalDerivative next v expression) := by
  induction expression with
  | atom i => trivial
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft hexpression.1, ihRight hexpression.2⟩
  | smul coefficient body ih =>
      refine ⟨⟨hexpression.1, ih hexpression.2⟩, ⟨?_, hexpression.2⟩⟩
      exact (hexpression.1.fderiv_of_isOpen hU (by simp)).clm_apply
        contDiffOn_const

theorem coefficientsContDiffOn_iteratedDirectionalDerivative
    {U : Set E} (hU : IsOpen U) {expression : SmoothLinearExpr E ι}
    (hexpression : CoefficientsContDiffOn U expression)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (directions : List (Fin 2)) :
    CoefficientsContDiffOn U
      (iteratedDirectionalDerivative next w directions expression) := by
  induction directions generalizing expression with
  | nil => exact hexpression
  | cons q directions ih =>
      exact ih (coefficientsContDiffOn_directionalDerivative hU hexpression
        (next q) (w q))

/-- Every top-level summand has a smooth compact coefficient supported in
`U`.  Nested bodies need only have smooth coefficients: the outer compact
factor is enough to globalize all of their local weak data. -/
def CoefficientsLocalized (U : Set E) : SmoothLinearExpr E ι → Prop
  | atom _ => False
  | add left right => CoefficientsLocalized U left ∧ CoefficientsLocalized U right
  | smul coefficient body =>
      ContDiff ℝ ∞ coefficient ∧ HasCompactSupport coefficient ∧
        tsupport coefficient ⊆ U ∧ CoefficientsSmooth body

theorem coefficientsLocalized_directionalDerivative
    {U : Set E} {expression : SmoothLinearExpr E ι}
    (h : CoefficientsLocalized U expression) (next : ι → ι) (v : E) :
    CoefficientsLocalized U (directionalDerivative next v expression) := by
  induction expression with
  | atom i => exact h.elim
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih =>
      refine ⟨⟨h.1, h.2.1, h.2.2.1,
        coefficientsSmooth_directionalDerivative h.2.2.2 next v⟩,
        ?_⟩
      exact ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const,
        h.2.1.fderiv_apply ℝ v,
        (EuclideanClosable.tsupport_fderiv_apply_subset v).trans h.2.2.1,
        h.2.2.2⟩

theorem coefficientsLocalized_iteratedDirectionalDerivative
    {U : Set E} {expression : SmoothLinearExpr E ι}
    (h : CoefficientsLocalized U expression)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (directions : List (Fin 2)) :
    CoefficientsLocalized U
      (iteratedDirectionalDerivative next w directions expression) := by
  induction directions generalizing expression with
  | nil => exact h
  | cons q directions ih =>
      exact ih (coefficientsLocalized_directionalDerivative h (next q) (w q))

/-- A structural predicate asserting a property only for atoms occurring in
an expression. -/
def AtomsSatisfy (P : ι → Prop) : SmoothLinearExpr E ι → Prop
  | atom i => P i
  | add left right => AtomsSatisfy P left ∧ AtomsSatisfy P right
  | smul _ body => AtomsSatisfy P body

/-- Integrability condition on every multiplier occurring in a smooth
linear expression.  This is separate from smoothness because one-sided
geometric coefficients acquire their `L∞` bounds from compact support and
boundary regularity. -/
def CoefficientsMemLpTop [MeasurableSpace E]
    (mu : Measure E) : SmoothLinearExpr E ι → Prop
  | atom _ => True
  | add left right =>
      CoefficientsMemLpTop mu left ∧ CoefficientsMemLpTop mu right
  | smul coefficient body =>
      MemLp coefficient (⊤ : ENNReal) mu ∧ CoefficientsMemLpTop mu body

theorem AtomsSatisfy.mono {P Q : ι → Prop}
    {expression : SmoothLinearExpr E ι}
    (h : AtomsSatisfy P expression) (hPQ : ∀ i, P i → Q i) :
    AtomsSatisfy Q expression := by
  induction expression with
  | atom i => exact hPQ i h
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih => exact ih h

theorem AtomsSatisfy.directionalDerivative
    {P Q : ι → Prop} {expression : SmoothLinearExpr E ι}
    (h : AtomsSatisfy P expression) (next : ι → ι) (v : E)
    (hkeep : ∀ i, P i → Q i)
    (hnext : ∀ i, P i → Q (next i)) :
    AtomsSatisfy Q (directionalDerivative next v expression) := by
  induction expression with
  | atom i => exact hnext i h
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih => exact ⟨ih h, h.mono hkeep⟩

section ExpressionMemLp

variable [MeasurableSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A finite smooth linear expression is `L²` once all its atoms are `L²`
and every displayed scalar multiplier is `L∞`. -/
theorem eval_memLp_of_atoms_of_coefficients
    {mu : Measure E} {atomValue : ι → E → ℝ}
    {expression : SmoothLinearExpr E ι}
    (hatoms : AtomsSatisfy
      (fun atom ↦ MemLp (atomValue atom) 2 mu) expression)
    (hcoeff : CoefficientsMemLpTop mu expression) :
    MemLp (eval atomValue expression) 2 mu := by
  induction expression with
  | atom atom => exact hatoms
  | add left right ihLeft ihRight =>
      exact (ihLeft hatoms.1 hcoeff.1).add (ihRight hatoms.2 hcoeff.2)
  | smul coefficient body ih =>
      exact hcoeff.1.fun_mul (r := 2) (ih hatoms hcoeff.2)

end ExpressionMemLp

/-- Evaluation is local in the atoms that actually occur in the expression. -/
theorem eval_eqOn_of_atomsSatisfy
    {U : Set E} {expression : SmoothLinearExpr E ι}
    {atomValue atomValue' : ι → E → ℝ}
    (hatoms : AtomsSatisfy
      (fun i ↦ Set.EqOn (atomValue i) (atomValue' i) U) expression) :
    Set.EqOn (eval atomValue expression) (eval atomValue' expression) U := by
  induction expression with
  | atom i => exact hatoms
  | add left right ihLeft ihRight =>
      intro x hx
      simp only [eval, ihLeft hatoms.1 hx, ihRight hatoms.2 hx]
  | smul coefficient body ih =>
      intro x hx
      simp only [eval, ih hatoms hx]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Exact finite atom obligation for differentiating one expression.  Unlike
a universal atom hypothesis, this predicate asks only for atoms that actually
occur in the syntax tree and therefore cannot hide an infinite weak jet. -/
def AtomsHaveWeakDerivative (μ : Measure E) (U : Set E)
    (atomValue : ι → E → ℝ) (next : ι → ι) (v : E) :
    SmoothLinearExpr E ι → Prop
  | atom i => HasWeakLineDerivAtOnLocallyL2 μ
      (atomValue i) (atomValue (next i)) v U
  | add left right =>
      AtomsHaveWeakDerivative μ U atomValue next v left ∧
        AtomsHaveWeakDerivative μ U atomValue next v right
  | smul _ body => AtomsHaveWeakDerivative μ U atomValue next v body

theorem atomsHaveWeakDerivative_of_atomsSatisfy {U : Set E}
    (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : SmoothLinearExpr E ι)
    (h : AtomsSatisfy
      (fun i ↦ HasWeakLineDerivAtOnLocallyL2 μ
        (atomValue i) (atomValue (next i)) v U) expression) :
    AtomsHaveWeakDerivative μ U atomValue next v expression := by
  induction expression with
  | atom i => exact h
  | add left right ihLeft ihRight => exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih => exact ih h

theorem atomsHaveWeakDerivative_of_forall {U : Set E}
    (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (hatom : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ
      (atomValue i) (atomValue (next i)) v U)
    (expression : SmoothLinearExpr E ι) :
    AtomsHaveWeakDerivative μ U atomValue next v expression := by
  induction expression with
  | atom i => exact hatom i
  | add left right ihLeft ihRight => exact ⟨ihLeft, ihRight⟩
  | smul coefficient body ih => exact ih

/-- Evaluation commutes with formal differentiation under the exact finite
atom obligations of the expression. -/
theorem hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
    {U : Set E} (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : SmoothLinearExpr E ι)
    (hatoms : AtomsHaveWeakDerivative μ U atomValue next v expression)
    (hexpression : CoefficientsSmooth expression) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval atomValue expression)
      (eval atomValue (directionalDerivative next v expression)) v U := by
  induction expression with
  | atom i => exact hatoms
  | add left right ihLeft ihRight =>
      exact (ihLeft hatoms.1 hexpression.1).add
        (ihRight hatoms.2 hexpression.2)
  | smul coefficient body ih =>
      have hbody : HasWeakLineDerivAtOnLocallyL2 μ
          (eval atomValue body)
          (eval atomValue (directionalDerivative next v body)) v U :=
        ih hatoms hexpression.2
      have hproduct : HasWeakLineDerivAtOnLocallyL2 μ
          (fun x ↦ coefficient x * eval atomValue body x)
          (fun x ↦ coefficient x *
              eval atomValue (directionalDerivative next v body) x +
            eval atomValue body x * fderiv ℝ coefficient x v) v U :=
        hbody.mul_smooth_locallyL2 hexpression.1
      apply hproduct.congr_on
      · intro x _hx
        rfl
      · intro x _hx
        simp only [eval, directionalDerivative]
        ring

/-- Local-coefficient version of expression differentiation.  Coefficients
need only be smooth on the open domain on which the weak graph is used. -/
theorem hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
    {U : Set E} (hU : IsOpen U)
    (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : SmoothLinearExpr E ι)
    (hatoms : AtomsHaveWeakDerivative μ U atomValue next v expression)
    (hexpression : CoefficientsContDiffOn U expression) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval atomValue expression)
      (eval atomValue (directionalDerivative next v expression)) v U := by
  induction expression with
  | atom i => exact hatoms
  | add left right ihLeft ihRight =>
      exact (ihLeft hatoms.1 hexpression.1).add
        (ihRight hatoms.2 hexpression.2)
  | smul coefficient body ih =>
      have hbody : HasWeakLineDerivAtOnLocallyL2 μ
          (eval atomValue body)
          (eval atomValue (directionalDerivative next v body)) v U :=
        ih hatoms hexpression.2
      have hproduct : HasWeakLineDerivAtOnLocallyL2 μ
          (fun x ↦ coefficient x * eval atomValue body x)
          (fun x ↦ coefficient x *
              eval atomValue (directionalDerivative next v body) x +
            eval atomValue body x * fderiv ℝ coefficient x v) v U :=
        WeakC1Multiplier.mul_contDiffOn hbody hU
          (hexpression.1.of_le (by norm_num))
      apply hproduct.congr_on
      · intro x _hx
        rfl
      · intro x _hx
        simp only [eval, directionalDerivative]
        ring

/-- Compact top-level coefficients turn a local formal expression derivative
into a genuine global `L²` weak derivative pair. -/
theorem globalize_eval_directionalDerivative_of_atoms
    {U : Set E} (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : SmoothLinearExpr E ι)
    (hlocalized : CoefficientsLocalized U expression)
    (hatoms : AtomsHaveWeakDerivative μ U atomValue next v expression) :
    MemLp (eval atomValue expression) 2 μ ∧
      MemLp (eval atomValue (directionalDerivative next v expression)) 2 μ ∧
      HasWeakLineDerivAt μ (eval atomValue expression)
        (eval atomValue (directionalDerivative next v expression)) v := by
  induction expression with
  | atom i => exact hlocalized.elim
  | add left right ihLeft ihRight =>
      obtain ⟨hleft, hdleft, hwleft⟩ := ihLeft hlocalized.1 hatoms.1
      obtain ⟨hright, hdright, hwright⟩ := ihRight hlocalized.2 hatoms.2
      refine ⟨hleft.add hright, hdleft.add hdright, ?_⟩
      apply hwleft.add hwright
      · intro φ hφ hφc
        exact integrable_mul_fderiv_test_of_memLp_restrict v
          (hleft.restrict Set.univ) hφ hφc (subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_fderiv_test_of_memLp_restrict v
          (hright.restrict Set.univ) hφ hφc (subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_test_of_memLp_restrict
          (hdleft.restrict Set.univ) hφ.continuous hφc (subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_test_of_memLp_restrict
          (hdright.restrict Set.univ) hφ.continuous hφc (subset_univ _)
  | smul coefficient body ih =>
      have hbody :=
        hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
          atomValue next v body hatoms hlocalized.2.2.2
      obtain ⟨hbase, hderivative, hweak⟩ :=
        hbody.mul_smooth_global hlocalized.1 hlocalized.2.1
          hlocalized.2.2.1
      have hderivative' : MemLp
          (eval atomValue
            (directionalDerivative next v (.smul coefficient body))) 2 μ := by
        apply hderivative.ae_eq
        exact Filter.Eventually.of_forall fun x ↦ by
          simp only [eval, directionalDerivative]
          ring
      refine ⟨hbase, hderivative', ?_⟩
      apply hweak.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [eval, directionalDerivative]
        ring

/-- Evaluation commutes with the formal directional derivative at the level
of compact-local weak derivatives.  All local `L²` slots are retained by the
proved sum and smooth-product rules. -/
theorem hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative
    {U : Set E} (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (hatom : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ
      (atomValue i) (atomValue (next i)) v U)
    (expression : SmoothLinearExpr E ι)
    (hexpression : CoefficientsSmooth expression) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval atomValue expression)
      (eval atomValue (directionalDerivative next v expression)) v U := by
  exact hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
    atomValue next v expression
      (atomsHaveWeakDerivative_of_forall atomValue next v hatom expression)
      hexpression

/-- The same weak product-rule engine applies after any finite word of formal
derivatives.  This statement is uniform in the word length; no derivative
order is hard-coded. -/
theorem hasWeakLineDerivAtOnLocallyL2_eval_iterated_step
    {U : Set E} (atomValue : ι → E → ℝ)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (hatom : ∀ q i, HasWeakLineDerivAtOnLocallyL2 μ
      (atomValue i) (atomValue (next q i)) (w q) U)
    (expression : SmoothLinearExpr E ι)
    (hexpression : CoefficientsSmooth expression)
    (directions : List (Fin 2)) (q : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (eval atomValue (iteratedDirectionalDerivative next w directions expression))
      (eval atomValue (directionalDerivative (next q) (w q)
        (iteratedDirectionalDerivative next w directions expression)))
      (w q) U :=
  hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative
    atomValue (next q) (w q) (hatom q)
      (iteratedDirectionalDerivative next w directions expression)
      (coefficientsSmooth_iteratedDirectionalDerivative
        hexpression next w directions)

end SmoothLinearExpr

end SteklovLean.WeakSmoothLinearExpression

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.eval_eqOn_of_atomsSatisfy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.eval_eqOn_of_atomsSatisfy

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.globalize_eval_directionalDerivative_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.globalize_eval_directionalDerivative_of_atoms

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_iterated_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_iterated_step

/-- info: 'SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSmoothLinearExpression.SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
