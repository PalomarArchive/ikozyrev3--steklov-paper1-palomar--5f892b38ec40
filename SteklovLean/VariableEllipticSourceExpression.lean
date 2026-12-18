module

public import SteklovLean.VariableEllipticDifferentiatedWeakEquation
public import SteklovLean.WeakSmoothLinearExpression

@[expose] public section

/-!
# Recursive sources for differentiated variable elliptic equations

For a divergence equation with smooth principal matrix `a`, the equation for
a directional derivative has source

`D_q oldSource - source w (D_q a) oldGradient oldHessian`.

The same formula applies at every derivative order.  This file represents the
result as a `SmoothLinearExpr`, indexed by arbitrary-order load and gradient
jets.  Consequently the source at order `n + 1` is constructed from the source
at order `n` without spelling out an order-specific Leibniz expansion.

Direction words are stored newest first.  Thus the atom indexed by `q :: qs`
is the derivative in direction `q` of the atom indexed by `qs`.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators

namespace SteklovLean.VariableEllipticSourceExpression

open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation
open WeakSmoothLinearExpression
open WeakDeriv

set_option autoImplicit false

/-- Atomic fields needed by every differentiated source: derivatives of the
original load and derivatives of each component of the original gradient. -/
inductive SourceAtom where
  | load (directions : List (Fin 2))
  | gradient (component : Fin 2) (directions : List (Fin 2))
  deriving DecidableEq

/-- Differential order carried by a source atom. -/
def SourceAtom.order : SourceAtom → ℕ
  | .load directions => directions.length
  | .gradient _ directions => directions.length

/-- Prepending a direction selects the corresponding derivative atom. -/
def SourceAtom.next (q : Fin 2) : SourceAtom → SourceAtom
  | .load directions => .load (q :: directions)
  | .gradient component directions => .gradient component (q :: directions)

@[simp] theorem SourceAtom.order_next (q : Fin 2) (atom : SourceAtom) :
    (atom.next q).order = atom.order + 1 := by
  cases atom <;> simp [SourceAtom.next, SourceAtom.order]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev SourceExpr := SmoothLinearExpr E SourceAtom

/-- The two-term sum over `Fin 2`, kept syntactic so expressions remain
manifestly finite. -/
def sumFinTwo (term : Fin 2 → SourceExpr (E := E)) : SourceExpr (E := E) :=
  .add (term 0) (term 1)

theorem eval_sumFinTwo (atomValue : SourceAtom → E → ℝ)
    (term : Fin 2 → SourceExpr (E := E)) :
    SmoothLinearExpr.eval atomValue (sumFinTwo term) =
      fun x ↦ ∑ i : Fin 2, SmoothLinearExpr.eval atomValue (term i) x := by
  funext x
  simp [sumFinTwo, SmoothLinearExpr.eval, Fin.sum_univ_two]

/-- Expression for `source w (D_q a) G_qs H_qs`.  The leading minus sign is
part of `VariableEllipticWeakDivergence.source`. -/
def sourceCorrection (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2) : SourceExpr (E := E) :=
  .smul (fun _ ↦ (-1 : ℝ))
    (sumFinTwo fun i ↦ sumFinTwo fun j ↦
      .add
        (.smul (coefficientDirectionalDerivative (w q) a i j)
          (.atom (.gradient j (i :: directions))))
        (.smul
          (fun x ↦ fderiv ℝ
            (coefficientDirectionalDerivative (w q) a i j) x (w i))
          (.atom (.gradient j directions))))

/-- One order-independent source update.  The first summand is the derivative
of the old equation source; the second subtracts the differentiated-
coefficient correction. -/
def sourceStep (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (oldSource : SourceExpr (E := E)) : SourceExpr (E := E) :=
  .add
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q) (w q) oldSource)
    (.smul (fun _ ↦ (-1 : ℝ)) (sourceCorrection w a directions q))

/-- Source expression for the equation differentiated along a newest-first
word. -/
def equationSource (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ) :
    List (Fin 2) → SourceExpr (E := E)
  | [] => .atom (.load [])
  | q :: directions =>
      sourceStep w a directions q (equationSource w a directions)

/-- Every gradient atom in the correction added at order `n + 1` has a
direction word of length at most `n + 1`; no load atom occurs there. -/
theorem atomsSatisfy_sourceCorrection
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ match atom with
        | .load _ => False
        | .gradient _ atomDirections =>
            atomDirections.length ≤ directions.length + 1)
      (sourceCorrection w a directions q) := by
  simp [sourceCorrection, sumFinTwo, SmoothLinearExpr.AtomsSatisfy]

/-- Finite order bound for the recursive source. At order `n`, every load and
gradient atom has order at most `n`. -/
theorem atomsSatisfy_equationSource_order
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (directions : List (Fin 2)) :
    SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ match atom with
        | .load atomDirections =>
            atomDirections.length ≤ directions.length
        | .gradient _ atomDirections =>
            atomDirections.length ≤ directions.length)
      (equationSource w a directions) := by
  induction directions with
  | nil => simp [equationSource, SmoothLinearExpr.AtomsSatisfy]
  | cons q directions ih =>
      simp only [equationSource, sourceStep, SmoothLinearExpr.AtomsSatisfy]
      refine ⟨ih.directionalDerivative (SourceAtom.next q) (w q) ?_ ?_, ?_⟩
      · intro atom hatom
        cases atom with
        | load atomDirections =>
            simpa using hatom.trans (Nat.le_succ _)
        | gradient component atomDirections =>
            simpa using hatom.trans (Nat.le_succ _)
      · intro atom hatom
        cases atom with
        | load atomDirections =>
            simpa [SourceAtom.next] using Nat.succ_le_succ hatom
        | gradient component atomDirections =>
            simpa [SourceAtom.next] using Nat.succ_le_succ hatom
      · exact (atomsSatisfy_sourceCorrection w a directions q).mono (by
          intro atom hatom
          cases atom with
          | load atomDirections => exact hatom.elim
          | gradient component atomDirections => simpa using hatom)

/-- Differentiating a recursive source along an additional finite word raises
the order of every occurring atom by at most the length of that word. -/
theorem atomsSatisfy_iterated_equationSource_order
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (directions derivatives : List (Fin 2)) :
    SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ atom.order ≤ directions.length + derivatives.length)
      (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
        derivatives (equationSource w a directions)) := by
  have hbase : SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ atom.order ≤ directions.length)
      (equationSource w a directions) := by
    exact (atomsSatisfy_equationSource_order w a directions).mono (by
      intro atom hatom
      cases atom with
      | load atomDirections => exact hatom
      | gradient component atomDirections => exact hatom)
  have hgeneral : ∀ {expression : SourceExpr (E := E)} {n : ℕ},
      SmoothLinearExpr.AtomsSatisfy (fun atom ↦ atom.order ≤ n) expression →
      SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ n + derivatives.length)
        (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
          derivatives expression) := by
    intro expression n h
    induction derivatives generalizing expression n with
    | nil =>
        simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using h
    | cons q derivatives ih =>
        have hstep : SmoothLinearExpr.AtomsSatisfy
            (fun atom ↦ atom.order ≤ n + 1)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (w q) expression) :=
          h.directionalDerivative (SourceAtom.next q) (w q)
            (by intro atom hatom; omega)
            (by
              intro atom hatom
              rw [SourceAtom.order_next]
              omega)
        simpa only [SmoothLinearExpr.iteratedDirectionalDerivative,
          List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih hstep)
  exact hgeneral (expression := equationSource w a directions)
    (n := directions.length) hbase

/-- At the top order there is only one load atom: the derivative word of the
equation itself.  Lower-order load atoms may remain from differentiating
coefficient factors, while gradient atoms need only satisfy the usual order
bound. -/
theorem atomsSatisfy_equationSource_load_top
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (directions : List (Fin 2)) :
    SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ match atom with
        | .load atomDirections =>
            atomDirections.length ≤ directions.length ∧
              (atomDirections.length = directions.length →
                atomDirections = directions)
        | .gradient _ atomDirections =>
            atomDirections.length ≤ directions.length)
      (equationSource w a directions) := by
  induction directions with
  | nil =>
      simp [equationSource, SmoothLinearExpr.AtomsSatisfy]
  | cons q directions ih =>
      simp only [equationSource, sourceStep, SmoothLinearExpr.AtomsSatisfy]
      refine ⟨ih.directionalDerivative (SourceAtom.next q) (w q) ?_ ?_, ?_⟩
      · intro atom hatom
        cases atom with
        | load atomDirections =>
            refine ⟨hatom.1.trans (Nat.le_succ _), ?_⟩
            intro hlength
            simp only [List.length_cons] at hlength
            omega
        | gradient component atomDirections =>
            exact hatom.trans (Nat.le_succ _)
      · intro atom hatom
        cases atom with
        | load atomDirections =>
            refine ⟨?_, ?_⟩
            · simpa [SourceAtom.next] using Nat.succ_le_succ hatom.1
            · intro hlength
              have htail : atomDirections.length = directions.length := by
                simpa [SourceAtom.next] using hlength
              simp [hatom.2 htail]
        | gradient component atomDirections =>
            simpa [SourceAtom.next] using Nat.succ_le_succ hatom
      · exact (atomsSatisfy_sourceCorrection w a directions q).mono (by
          intro atom hatom
          cases atom with
          | load atomDirections => exact hatom.elim
          | gradient component atomDirections => simpa using hatom)

theorem coefficientsSmooth_sourceCorrection
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.CoefficientsSmooth
      (sourceCorrection w a directions q) := by
  have hb (i j : Fin 2) :
      ContDiff ℝ ∞ (coefficientDirectionalDerivative (w q) a i j) :=
    coefficientDirectionalDerivative_contDiff (w q) a has i j
  have hdb (i j : Fin 2) : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ
        (coefficientDirectionalDerivative (w q) a i j) x (w i)) :=
    (hb i j).fderiv_right (by simp) |>.clm_apply contDiff_const
  simp only [sourceCorrection, sumFinTwo,
    SmoothLinearExpr.CoefficientsSmooth]
  exact ⟨contDiff_const,
    ⟨⟨⟨hb 0 0, trivial⟩, ⟨hdb 0 0, trivial⟩⟩,
      ⟨⟨hb 0 1, trivial⟩, ⟨hdb 0 1, trivial⟩⟩⟩,
    ⟨⟨⟨hb 1 0, trivial⟩, ⟨hdb 1 0, trivial⟩⟩,
      ⟨⟨hb 1 1, trivial⟩, ⟨hdb 1 1, trivial⟩⟩⟩⟩

theorem coefficientsSmooth_equationSource
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (directions : List (Fin 2)) :
    SmoothLinearExpr.CoefficientsSmooth (equationSource w a directions) := by
  induction directions with
  | nil => trivial
  | cons q directions ih =>
      exact ⟨
        SmoothLinearExpr.coefficientsSmooth_directionalDerivative
          ih (SourceAtom.next q) (w q),
        ⟨contDiff_const,
          coefficientsSmooth_sourceCorrection w a has directions q⟩⟩

theorem coefficientsContDiffOn_sourceCorrection
    {U : Set E} (hU : IsOpen U)
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.CoefficientsContDiffOn U
      (sourceCorrection w a directions q) := by
  have hb (i j : Fin 2) : ContDiffOn ℝ ∞
      (coefficientDirectionalDerivative (w q) a i j) U :=
    ((has i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hdb (i j : Fin 2) : ContDiffOn ℝ ∞
      (fun x ↦ fderiv ℝ
        (coefficientDirectionalDerivative (w q) a i j) x (w i)) U :=
    ((hb i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  simp only [sourceCorrection, sumFinTwo,
    SmoothLinearExpr.CoefficientsContDiffOn]
  exact ⟨contDiffOn_const,
    ⟨⟨⟨hb 0 0, trivial⟩, ⟨hdb 0 0, trivial⟩⟩,
      ⟨⟨hb 0 1, trivial⟩, ⟨hdb 0 1, trivial⟩⟩⟩,
    ⟨⟨⟨hb 1 0, trivial⟩, ⟨hdb 1 0, trivial⟩⟩,
      ⟨⟨hb 1 1, trivial⟩, ⟨hdb 1 1, trivial⟩⟩⟩⟩

theorem coefficientsContDiffOn_equationSource
    {U : Set E} (hU : IsOpen U)
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (directions : List (Fin 2)) :
    SmoothLinearExpr.CoefficientsContDiffOn U
      (equationSource w a directions) := by
  induction directions with
  | nil => trivial
  | cons q directions ih =>
      exact ⟨
        SmoothLinearExpr.coefficientsContDiffOn_directionalDerivative
          hU ih (SourceAtom.next q) (w q),
        ⟨contDiffOn_const,
          coefficientsContDiffOn_sourceCorrection hU w a has directions q⟩⟩

/-- Interpret source atoms by concrete load and gradient jets. -/
def atomValue (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ) : SourceAtom → E → ℝ
  | .load directions => loadJet directions
  | .gradient component directions => gradientJet component directions

theorem eval_sourceCorrection
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (sourceCorrection w a directions q) =
      source w (coefficientDirectionalDerivative (w q) a)
        (fun j ↦ gradientJet j directions)
        (fun j i ↦ gradientJet j (i :: directions)) := by
  funext x
  simp only [sourceCorrection, sumFinTwo, SmoothLinearExpr.eval, atomValue,
    source, Fin.sum_univ_two]
  ring

/-- The semantic value of `sourceStep` is exactly the already verified
`differentiatedSource` formula, at every order. -/
theorem eval_sourceStep
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (oldSource : SourceExpr (E := E)) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (sourceStep w a directions q oldSource) =
      differentiatedSource w (w q) a
        (fun j ↦ gradientJet j directions)
        (fun j i ↦ gradientJet j (i :: directions))
        (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (w q) oldSource)) := by
  funext x
  simp only [sourceStep, SmoothLinearExpr.eval, differentiatedSource]
  rw [eval_sourceCorrection]
  ring

/-- Recursive source evaluation obeys the same `differentiatedSource` update
at every nonzero order. -/
theorem eval_equationSource_cons
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a (q :: directions)) =
      differentiatedSource w (w q) a
        (fun j ↦ gradientJet j directions)
        (fun j i ↦ gradientJet j (i :: directions))
        (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (w q) (equationSource w a directions))) := by
  exact eval_sourceStep w a loadJet gradientJet directions q
    (equationSource w a directions)

/-- Explicit first derivative of the source in a once-differentiated
variable-coefficient equation.  This is the finite third-jet identity used
at a boundary: it exposes exactly the four Leibniz terms whose one-sided
representatives can be estimated on the closed half-space. -/
theorem eval_directionalDerivative_equationSource_singleton
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ) (k q : Fin 2) :
    SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a [k])) =
      fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (coefficientDirectionalDerivative (w k) a i j) x (w q) *
            gradientJet j [i] x +
          coefficientDirectionalDerivative (w k) a i j x *
            gradientJet j [q, i] x +
          fderiv ℝ (fun y ↦ fderiv ℝ
            (coefficientDirectionalDerivative (w k) a i j) y (w i))
              x (w q) * gradientJet j [] x +
          fderiv ℝ (coefficientDirectionalDerivative (w k) a i j) x (w i) *
            gradientJet j [q] x) := by
  funext x
  simp [equationSource, sourceStep, sourceCorrection, sumFinTwo,
    SmoothLinearExpr.directionalDerivative, SmoothLinearExpr.eval, atomValue,
    SourceAtom.next, coefficientDirectionalDerivative, Fin.sum_univ_two]
  ring

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Exact finite-jet form of the arbitrary-order source derivative.  Its
`hatoms` premise contains only load and gradient atoms that occur in this
particular `equationSource`; it does not quantify over a pre-existing
all-order jet. -/
theorem hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative μ U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a directions)) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions))
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a directions)))
      (w q) U := by
  exact
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a directions) hatoms
      (coefficientsSmooth_equationSource w a has directions)

/-- Local geometric form of finite-jet source differentiation.  The
coefficient matrix need only be smooth on the open equation domain. -/
theorem hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
    {U : Set E} (hU : IsOpen U) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative μ U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a directions)) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions))
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a directions)))
      (w q) U := by
  exact
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
      hU (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a directions) hatoms
      (coefficientsContDiffOn_equationSource hU w a has directions)

/-- A source may be differentiated using a freshly chosen finite jet.  Only
the value of the source itself must agree with the old representation on the
local domain; the derivative representation is allowed to use the new slots
produced by the current elliptic gain. -/
theorem hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_congr
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (oldLoadJet : List (Fin 2) → E → ℝ)
    (oldGradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (newLoadJet : List (Fin 2) → E → ℝ)
    (newGradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative μ U
      (atomValue newLoadJet newGradientJet) (SourceAtom.next q) (w q)
      (equationSource w a directions))
    (hsource : ∀ x ∈ U,
      SmoothLinearExpr.eval (atomValue newLoadJet newGradientJet)
          (equationSource w a directions) x =
        SmoothLinearExpr.eval (atomValue oldLoadJet oldGradientJet)
          (equationSource w a directions) x) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (SmoothLinearExpr.eval (atomValue oldLoadJet oldGradientJet)
        (equationSource w a directions))
      (SmoothLinearExpr.eval (atomValue newLoadJet newGradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a directions)))
      (w q) U := by
  have hnew := hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms
    w a has newLoadJet newGradientJet directions q hatoms
  exact hnew.congr_on hsource (fun _x _hx ↦ rfl)

/-- Usable finite-order source derivative. At equation order `n`, it asks for
the order-`n → n+1` load derivatives and gradient derivatives only through
order `n → n+1`. No component above the current finite stage is assumed. -/
theorem hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2)
    (hload : ∀ atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 μ
        (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) U)
    (hgradient : ∀ j atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 μ
        (gradientJet j atomDirections)
        (gradientJet j (q :: atomDirections)) (w q) U) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions))
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a directions)))
      (w q) U := by
  apply hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms
    w a has loadJet gradientJet directions q
  apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
  exact (atomsSatisfy_equationSource_order w a directions).mono (by
    intro atom hatom
    cases atom with
    | load atomDirections => exact hload atomDirections hatom
    | gradient component atomDirections =>
        exact hgradient component atomDirections hatom)

/-- For arbitrary derivative order, the recursively constructed equation
source has the next compact-local weak derivative whenever the load and
gradient jet atoms do.  The proof is one application of the generic smooth
linear-expression engine, independent of the length of `directions`. -/
theorem hasWeakLineDerivAtOnLocallyL2_equationSource
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (hload : ∀ q directions, HasWeakLineDerivAtOnLocallyL2 μ
      (loadJet directions) (loadJet (q :: directions)) (w q) U)
    (hgradient : ∀ q j directions, HasWeakLineDerivAtOnLocallyL2 μ
      (gradientJet j directions) (gradientJet j (q :: directions)) (w q) U)
    (directions : List (Fin 2)) (q : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions))
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (w q) (equationSource w a directions)))
      (w q) U := by
  apply hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms
    w a has loadJet gradientJet directions q
  apply SmoothLinearExpr.atomsHaveWeakDerivative_of_forall
  intro atom
  cases atom with
  | load atomDirections => exact hload q atomDirections
  | gradient component atomDirections =>
      exact hgradient q component atomDirections

end SteklovLean.VariableEllipticSourceExpression

/-- info: 'SteklovLean.VariableEllipticSourceExpression.coefficientsSmooth_equationSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.coefficientsSmooth_equationSource

/-- info: 'SteklovLean.VariableEllipticSourceExpression.atomsSatisfy_equationSource_load_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.atomsSatisfy_equationSource_load_top

/-- info: 'SteklovLean.VariableEllipticSourceExpression.atomsSatisfy_iterated_equationSource_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.atomsSatisfy_iterated_equationSource_order

/-- info: 'SteklovLean.VariableEllipticSourceExpression.eval_sourceStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.eval_sourceStep

/-- info: 'SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource

/-- info: 'SteklovLean.VariableEllipticSourceExpression.eval_directionalDerivative_equationSource_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.eval_directionalDerivative_equationSource_singleton

/-- info: 'SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms

/-- info: 'SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on

/-- info: 'SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_congr

/-- info: 'SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
