module

public import SteklovLean.WeakLocalCutoffGlobal

@[expose] public section

/-!
# Arbitrary-order compact localization of a local weak jet

An iterated derivative of `ψ f`, with `ψ` smooth and compactly supported, is
a finite sum of terms `c · D_α f`; every coefficient `c` is a derivative of
`ψ` and therefore has the same compact support control.  This file encodes
that normal form and proves one order-independent globalization step.

Unlike `WeakThirdOrderCutoff`, no tensor rank is fixed here.  The formal
directional derivative maps a term `c · atom i` to
`c · atom (next i) + D_v c · atom i`.  If the required atom derivatives are
available compact-locally on `U`, and every coefficient is supported in `U`,
the evaluation and its formal derivative are genuine global `L²` functions
with a global weak derivative relation.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace SteklovLean.WeakCompactLinearExpression

open WeakDeriv

set_option autoImplicit false

inductive CompactLinearExpr (E : Type*) (ι : Type*) where
  | term (coefficient : E → ℝ) (atom : ι)
  | add (left right : CompactLinearExpr E ι)

namespace CompactLinearExpr

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (atomValue : ι → E → ℝ) : CompactLinearExpr E ι → E → ℝ
  | term coefficient atom => fun x ↦ coefficient x * atomValue atom x
  | add left right => fun x ↦ eval atomValue left x + eval atomValue right x

def directionalDerivative (next : ι → ι) (v : E) :
    CompactLinearExpr E ι → CompactLinearExpr E ι
  | term coefficient atom =>
      add (term coefficient (next atom))
        (term (fun x ↦ fderiv ℝ coefficient x v) atom)
  | add left right =>
      add (directionalDerivative next v left)
        (directionalDerivative next v right)

def iteratedDirectionalDerivative
    (next : Fin 2 → ι → ι) (w : Fin 2 → E) :
    List (Fin 2) → CompactLinearExpr E ι → CompactLinearExpr E ι
  | [], expression => expression
  | q :: directions, expression =>
      iteratedDirectionalDerivative next w directions
        (directionalDerivative (next q) (w q) expression)

theorem iteratedDirectionalDerivative_add
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (directions : List (Fin 2)) (left right : CompactLinearExpr E ι) :
    iteratedDirectionalDerivative next w directions (.add left right) =
      .add (iteratedDirectionalDerivative next w directions left)
        (iteratedDirectionalDerivative next w directions right) := by
  induction directions generalizing left right with
  | nil => rfl
  | cons q directions ih =>
      simp only [iteratedDirectionalDerivative, directionalDerivative]
      exact ih _ _

theorem iteratedDirectionalDerivative_append
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (firstDirections secondDirections : List (Fin 2))
    (expression : CompactLinearExpr E ι) :
    iteratedDirectionalDerivative next w (firstDirections ++ secondDirections)
        expression =
      iteratedDirectionalDerivative next w secondDirections
        (iteratedDirectionalDerivative next w firstDirections expression) := by
  induction firstDirections generalizing expression with
  | nil => rfl
  | cons q firstDirections ih =>
      simp only [List.cons_append, iteratedDirectionalDerivative]
      exact ih _

/-- On a neighborhood where its coefficient is constant, an iterated formal
Leibniz expression has only its principal atom left.  The reverse records
that direction words are stored newest first. -/
theorem eval_iteratedDirectionalDerivative_term_of_eventuallyEq_const
    (atomValue : List (Fin 2) → E → ℝ) (coefficient : E → ℝ)
    (w : Fin 2 → E) (directions seed : List (Fin 2)) {x : E} {c : ℝ}
    (hcoefficient : coefficient =ᶠ[𝓝 x] fun _ ↦ c) :
    eval atomValue
        (iteratedDirectionalDerivative
          (fun q atomDirections ↦ q :: atomDirections) w directions
          (.term coefficient seed)) x =
      c * atomValue (directions.reverse ++ seed) x := by
  induction directions generalizing coefficient seed c with
  | nil =>
      simp only [iteratedDirectionalDerivative, eval, List.reverse_nil,
        List.nil_append, hcoefficient.eq_of_nhds]
  | cons q directions ih =>
      let derivativeCoefficient : E → ℝ :=
        fun y ↦ fderiv ℝ coefficient y (w q)
      have hderivative : derivativeCoefficient =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcoefficient.eventuallyEq_nhds] with y hy
        have hfd : fderiv ℝ coefficient y = 0 := by
          simpa using (hy.fderiv_eq (𝕜 := ℝ))
        simp only [derivativeCoefficient, hfd, zero_apply]
      rw [show iteratedDirectionalDerivative
          (fun q atomDirections ↦ q :: atomDirections) w (q :: directions)
            (.term coefficient seed) =
          iteratedDirectionalDerivative
            (fun q atomDirections ↦ q :: atomDirections) w directions
            (.add (.term coefficient (q :: seed))
              (.term derivativeCoefficient seed)) by rfl]
      rw [iteratedDirectionalDerivative_add, eval]
      change eval atomValue
          (iteratedDirectionalDerivative
            (fun q atomDirections ↦ q :: atomDirections) w directions
            (.term coefficient (q :: seed))) x +
        eval atomValue
          (iteratedDirectionalDerivative
            (fun q atomDirections ↦ q :: atomDirections) w directions
            (.term derivativeCoefficient seed)) x = _
      rw [ih coefficient (q :: seed) (c := c) hcoefficient]
      rw [ih derivativeCoefficient seed (c := 0) hderivative]
      simp only [zero_mul, add_zero, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- Every coefficient is smooth, compactly supported, and supported inside
the local weak-jet domain. -/
def CoefficientsLocalized (U : Set E) : CompactLinearExpr E ι → Prop
  | term coefficient _ =>
      ContDiff ℝ ∞ coefficient ∧ HasCompactSupport coefficient ∧
        tsupport coefficient ⊆ U
  | add left right =>
      CoefficientsLocalized U left ∧ CoefficientsLocalized U right

/-- Evaluation of a compact linear expression has compact support as soon as
each coefficient does.  No support condition on the atom representatives is
needed: every term is multiplied by its compact coefficient. -/
theorem CoefficientsLocalized.eval_hasCompactSupport
    {U : Set E} {expression : CompactLinearExpr E ι}
    (h : CoefficientsLocalized U expression) (atomValue : ι → E → ℝ) :
    HasCompactSupport (eval atomValue expression) := by
  induction expression with
  | term coefficient atom =>
      exact h.2.1.mul_right
  | add left right ihLeft ihRight =>
      exact (ihLeft h.1).add (ihRight h.2)

/-- A property holds for every atom occurring in the compact normal form. -/
def AtomsSatisfy (P : ι → Prop) : CompactLinearExpr E ι → Prop
  | term _ atom => P atom
  | add left right => AtomsSatisfy P left ∧ AtomsSatisfy P right

theorem AtomsSatisfy.mono {P Q : ι → Prop}
    {expression : CompactLinearExpr E ι}
    (h : AtomsSatisfy P expression) (hPQ : ∀ i, P i → Q i) :
    AtomsSatisfy Q expression := by
  induction expression with
  | term coefficient atom => exact hPQ atom h
  | add left right ihLeft ihRight => exact ⟨ihLeft h.1, ihRight h.2⟩

theorem atomsSatisfy_directionalDerivative
    {P Q : ι → Prop} {expression : CompactLinearExpr E ι}
    (h : AtomsSatisfy P expression) (next : ι → ι) (v : E)
    (hkeep : ∀ i, P i → Q i) (hnext : ∀ i, P i → Q (next i)) :
    AtomsSatisfy Q (directionalDerivative next v expression) := by
  induction expression with
  | term coefficient atom => exact ⟨hnext atom h, hkeep atom h⟩
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩

theorem atomsSatisfy_iteratedDirectionalDerivative_length
    {expression : CompactLinearExpr E (List (Fin 2))} {n : ℕ}
    (h : AtomsSatisfy (fun atomDirections ↦ atomDirections.length ≤ n) expression)
    (w : Fin 2 → E) (directions : List (Fin 2)) :
    AtomsSatisfy (fun atomDirections ↦
      atomDirections.length ≤ n + directions.length)
      (iteratedDirectionalDerivative
        (fun q atomDirections ↦ q :: atomDirections) w directions expression) := by
  induction directions generalizing expression n with
  | nil => simpa [iteratedDirectionalDerivative] using h
  | cons q directions ih =>
      have hstep : AtomsSatisfy (fun atomDirections ↦
          atomDirections.length ≤ n + 1)
          (directionalDerivative (fun atomDirections ↦ q :: atomDirections)
            (w q) expression) :=
        atomsSatisfy_directionalDerivative h
          (fun atomDirections : List (Fin 2) ↦ q :: atomDirections) (w q)
          (by intro atomDirections ha; omega)
          (by
            intro atomDirections ha
            change (q :: atomDirections).length ≤ n + 1
            simp only [List.length_cons]
            omega)
      simpa [iteratedDirectionalDerivative, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using ih hstep

theorem coefficientsLocalized_directionalDerivative
    {U : Set E} {expression : CompactLinearExpr E ι}
    (h : CoefficientsLocalized U expression) (next : ι → ι) (v : E) :
    CoefficientsLocalized U (directionalDerivative next v expression) := by
  induction expression with
  | term coefficient atom =>
      refine ⟨h, ?_⟩
      refine ⟨?_, (h.2.1.fderiv_apply ℝ v), ?_⟩
      · exact (h.1.fderiv_right (by simp)).clm_apply contDiff_const
      · exact (EuclideanClosable.tsupport_fderiv_apply_subset v).trans h.2.2
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩

theorem coefficientsLocalized_iteratedDirectionalDerivative
    {U : Set E} {expression : CompactLinearExpr E ι}
    (h : CoefficientsLocalized U expression)
    (next : Fin 2 → ι → ι) (w : Fin 2 → E)
    (directions : List (Fin 2)) :
    CoefficientsLocalized U
      (iteratedDirectionalDerivative next w directions expression) := by
  induction directions generalizing expression with
  | nil => exact h
  | cons q directions ih =>
      exact ih (coefficientsLocalized_directionalDerivative h (next q) (w q))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Exact atom obligations for one globalization step. -/
def AtomsHaveWeakDerivative (μ : Measure E) (U : Set E)
    (atomValue : ι → E → ℝ) (next : ι → ι) (v : E) :
    CompactLinearExpr E ι → Prop
  | term _ atom => HasWeakLineDerivAtOnLocallyL2 μ
      (atomValue atom) (atomValue (next atom)) v U
  | add left right =>
      AtomsHaveWeakDerivative μ U atomValue next v left ∧
        AtomsHaveWeakDerivative μ U atomValue next v right

theorem atomsHaveWeakDerivative_of_atomsSatisfy
    {U : Set E} (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : CompactLinearExpr E ι)
    (h : AtomsSatisfy
      (fun atom ↦ HasWeakLineDerivAtOnLocallyL2 μ
        (atomValue atom) (atomValue (next atom)) v U) expression) :
    AtomsHaveWeakDerivative μ U atomValue next v expression := by
  induction expression with
  | term coefficient atom => exact h
  | add left right ihLeft ihRight => exact ⟨ihLeft h.1, ihRight h.2⟩

/-- One arbitrary-order compact localization step.  Both global `L²` slots
and their genuine global weak derivative are produced together. -/
theorem globalize_directionalDerivative
    {U : Set E} (atomValue : ι → E → ℝ) (next : ι → ι) (v : E)
    (expression : CompactLinearExpr E ι)
    (hcoeff : CoefficientsLocalized U expression)
    (hatoms : AtomsHaveWeakDerivative μ U atomValue next v expression) :
    MemLp (eval atomValue expression) 2 μ ∧
      MemLp (eval atomValue (directionalDerivative next v expression)) 2 μ ∧
      HasWeakLineDerivAt μ (eval atomValue expression)
        (eval atomValue (directionalDerivative next v expression)) v := by
  induction expression with
  | term coefficient atom =>
      obtain ⟨hbase, hderiv, hweak⟩ :=
        hatoms.mul_smooth_global hcoeff.1 hcoeff.2.1 hcoeff.2.2
      have hderiv' : MemLp
          (eval atomValue
            (directionalDerivative next v (.term coefficient atom))) 2 μ := by
        apply hderiv.ae_eq
        exact Eventually.of_forall fun x ↦ by
          simp only [eval, directionalDerivative]
          ring
      refine ⟨hbase, hderiv', ?_⟩
      apply hweak.congr (Eventually.of_forall fun _ ↦ rfl)
      exact Eventually.of_forall fun x ↦ by
        simp only [eval, directionalDerivative]
        ring
  | add left right ihLeft ihRight =>
      obtain ⟨hleft, hdleft, hwleft⟩ := ihLeft hcoeff.1 hatoms.1
      obtain ⟨hright, hdright, hwright⟩ := ihRight hcoeff.2 hatoms.2
      refine ⟨hleft.add hright, hdleft.add hdright, ?_⟩
      apply hwleft.add hwright
      · intro φ hφ hφc
        exact integrable_mul_fderiv_test_of_memLp_restrict v
          (hleft.restrict Set.univ) hφ hφc (by exact subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_fderiv_test_of_memLp_restrict v
          (hright.restrict Set.univ) hφ hφc (by exact subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_test_of_memLp_restrict
          (hdleft.restrict Set.univ) hφ.continuous hφc (by exact subset_univ _)
      · intro φ hφ hφc
        exact integrable_mul_test_of_memLp_restrict
          (hdright.restrict Set.univ) hφ.continuous hφc (by exact subset_univ _)

/-- The compact localization expression for a weak jet. Direction words in
the atom index are stored newest first. -/
def cutoffJetExpression (ψ : E → ℝ) (w : Fin 2 → E)
    (directions : List (Fin 2)) : CompactLinearExpr E (List (Fin 2)) :=
  iteratedDirectionalDerivative (fun q atomDirections ↦ q :: atomDirections)
    w directions (.term ψ [])

theorem coefficientsLocalized_cutoffJetExpression
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (w : Fin 2 → E) (directions : List (Fin 2)) :
    CoefficientsLocalized U (cutoffJetExpression ψ w directions) := by
  exact coefficientsLocalized_iteratedDirectionalDerivative (expression := .term ψ [])
    ⟨hψ, hψc, hψU⟩ (fun q atomDirections ↦ q :: atomDirections) w directions

/-- Every atom needed by the cutoff jet of order `n` has order at most `n`. -/
theorem atomsSatisfy_cutoffJetExpression_order
    (ψ : E → ℝ) (w : Fin 2 → E) (directions : List (Fin 2)) :
    AtomsSatisfy (fun atomDirections ↦
      atomDirections.length ≤ directions.length)
      (cutoffJetExpression ψ w directions) := by
  simpa [cutoffJetExpression] using
    atomsSatisfy_iteratedDirectionalDerivative_length
      (show AtomsSatisfy (fun atomDirections ↦ atomDirections.length ≤ 0)
        (.term ψ []) by simp [AtomsSatisfy]) w directions

/-- On a plateau of the cutoff, the arbitrary-order compact representative
is exactly the corresponding member of the original jet. -/
theorem eval_cutoffJetExpression_eq_of_eventually_one
    (ψ : E → ℝ) (jet : List (Fin 2) → E → ℝ) (w : Fin 2 → E)
    (directions : List (Fin 2)) {x : E}
    (hψ : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    eval jet (cutoffJetExpression ψ w directions) x =
      jet directions.reverse x := by
  simpa only [cutoffJetExpression, List.append_nil, one_mul] using
    eval_iteratedDirectionalDerivative_term_of_eventuallyEq_const
      jet ψ w directions [] hψ

theorem directionalDerivative_cutoffJetExpression
    (ψ : E → ℝ) (w : Fin 2 → E) (directions : List (Fin 2)) (q : Fin 2) :
    directionalDerivative (fun atomDirections ↦ q :: atomDirections) (w q)
        (cutoffJetExpression ψ w directions) =
      cutoffJetExpression ψ w (directions ++ [q]) := by
  rw [cutoffJetExpression, cutoffJetExpression,
    iteratedDirectionalDerivative_append]
  rfl

/-- A weak derivative relation for compact representatives restricts on a
cutoff plateau to the corresponding relation for the original jet. -/
theorem cutoffJetExpression_derivative_on_plateau
    {U : Set E} (ψ : E → ℝ) (jet : List (Fin 2) → E → ℝ)
    (w : Fin 2 → E) (directions : List (Fin 2)) (q : Fin 2)
    (derivative : E → ℝ)
    (hplateau : ∀ x ∈ U, ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (hweak : HasWeakLineDerivAtOnLocallyL2 μ
      (eval jet (cutoffJetExpression ψ w directions)) derivative (w q) U)
    (hderivative : ∀ x ∈ U,
      derivative x =
        eval jet
          (directionalDerivative (fun atomDirections ↦ q :: atomDirections)
            (w q) (cutoffJetExpression ψ w directions)) x) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (jet directions.reverse) (jet (q :: directions.reverse)) (w q) U := by
  apply hweak.congr_on
  · intro x hx
    exact eval_cutoffJetExpression_eq_of_eventually_one
      ψ jet w directions (hplateau x hx)
  · intro x hx
    rw [hderivative x hx, directionalDerivative_cutoffJetExpression]
    simpa only [List.reverse_append, List.reverse_singleton,
      List.singleton_append] using
      eval_cutoffJetExpression_eq_of_eventually_one
        ψ jet w (directions ++ [q]) (hplateau x hx)

/-- Arbitrary-order replacement for the fixed third-order cutoff package.
Only local jet derivatives through the current finite order are assumed. -/
theorem globalize_cutoffJetExpression_step
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ) (w : Fin 2 → E)
    (directions : List (Fin 2)) (q : Fin 2)
    (hjet : ∀ atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U) :
    MemLp (eval jet (cutoffJetExpression ψ w directions)) 2 μ ∧
      MemLp (eval jet (directionalDerivative
        (fun atomDirections ↦ q :: atomDirections) (w q)
          (cutoffJetExpression ψ w directions))) 2 μ ∧
      HasWeakLineDerivAt μ
        (eval jet (cutoffJetExpression ψ w directions))
        (eval jet (directionalDerivative
          (fun atomDirections ↦ q :: atomDirections) (w q)
            (cutoffJetExpression ψ w directions))) (w q) := by
  apply globalize_directionalDerivative jet
    (fun atomDirections ↦ q :: atomDirections) (w q)
      (cutoffJetExpression ψ w directions)
      (coefficientsLocalized_cutoffJetExpression ψ hψ hψc hψU w directions)
  apply atomsHaveWeakDerivative_of_atomsSatisfy
  exact (atomsSatisfy_cutoffJetExpression_order ψ w directions).mono
    (fun atomDirections h ↦ hjet atomDirections h)

/-- The complete arbitrary-order relocalization step.  It produces a global
compactly supported weak derivative pair for the next PDE cycle and, on any
inner plateau, returns the same pair as a local derivative of the original
jet. -/
theorem globalize_cutoffJetExpression_step_on_plateau
    {U V : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hplateau : ∀ x ∈ V, ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (jet : List (Fin 2) → E → ℝ) (w : Fin 2 → E)
    (directions : List (Fin 2)) (q : Fin 2)
    (hjet : ∀ atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U) :
    MemLp (eval jet (cutoffJetExpression ψ w directions)) 2 μ ∧
      MemLp (eval jet (directionalDerivative
        (fun atomDirections ↦ q :: atomDirections) (w q)
          (cutoffJetExpression ψ w directions))) 2 μ ∧
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet directions.reverse) (jet (q :: directions.reverse)) (w q) V := by
  obtain ⟨hbase, hderivative, hweak⟩ :=
    globalize_cutoffJetExpression_step ψ hψ hψc hψU jet w directions q hjet
  let derivative : E → ℝ :=
    eval jet (directionalDerivative
      (fun atomDirections ↦ q :: atomDirections) (w q)
        (cutoffJetExpression ψ w directions))
  have hweakLocal : HasWeakLineDerivAtOnLocallyL2 μ
      (eval jet (cutoffJetExpression ψ w directions)) derivative (w q) V := by
    refine ⟨hweak.toOn, ?_⟩
    intro K hK _hKV
    exact ⟨hbase.restrict K, hderivative.restrict K⟩
  refine ⟨hbase, hderivative, ?_⟩
  exact cutoffJetExpression_derivative_on_plateau
    ψ jet w directions q derivative hplateau hweakLocal (fun _ _ ↦ rfl)

end CompactLinearExpr

end SteklovLean.WeakCompactLinearExpression

/-- info: 'SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.CoefficientsLocalized.eval_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.CoefficientsLocalized.eval_hasCompactSupport

/-- info: 'SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.globalize_directionalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.globalize_directionalDerivative

/-- info: 'SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.globalize_cutoffJetExpression_step_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCompactLinearExpression.CompactLinearExpr.globalize_cutoffJetExpression_step_on_plateau
