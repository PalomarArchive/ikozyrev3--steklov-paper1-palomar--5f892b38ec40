module

public import SteklovLean.VariableEllipticCutoffSource
public import SteklovLean.VariableEllipticCutoffSecondDerivative
public import SteklovLean.VariableEllipticSourceExpression

@[expose] public section

/-!
# Arbitrary derivatives of a localized elliptic source

The localized source

`χ r - Σᵢ (Dᵢχ) (a∇u)ᵢ`

is represented once as a finite `SmoothLinearExpr`.  Formal differentiation
then produces every later cutoff commutator by the already-proved weak
Leibniz engine.  This replaces a separate hand-written formula at each
Sobolev order.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticCutoffSourceExpression

open WeakDeriv VariableEllipticWeakDivergence
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem fderiv_neg_apply (f : E → ℝ) (x v : E) :
    fderiv ℝ (fun y ↦ -f y) x v = -fderiv ℝ f x v := by
  change fderiv ℝ (-f) x v = _
  rw [fderiv_neg]
  rfl

/-- Syntactic form of the exact cutoff source. -/
def cutoffSourceExpression (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) : SourceExpr (E := E) :=
  .add
    (.smul χ (.atom (.load [])))
    (sumFinTwo fun i ↦
      .smul (fun x ↦ -fderiv ℝ χ x (w i))
        (sumFinTwo fun j ↦ .smul (a i j) (.atom (.gradient j []))))

/-- The symbolic expression has exactly the previously proved cutoff-source
semantics, including the sign of the flux commutator. -/
theorem eval_cutoffSourceExpression
    (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (cutoffSourceExpression χ w a) =
      VariableEllipticCutoffSource.source χ (loadJet []) a
        (fun j ↦ gradientJet j []) w := by
  funext x
  simp only [cutoffSourceExpression, sumFinTwo, SmoothLinearExpr.eval,
    atomValue, VariableEllipticCutoffSource.source, flux, Fin.sum_univ_two]
  ring

/-- The first formal derivative agrees with the established explicit
noncircular formula.  This anchors the arbitrary recursion to the old API. -/
theorem eval_directionalDerivative_cutoffSourceExpression
    (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ) (k : Fin 2) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k) (cutoffSourceExpression χ w a)) =
      VariableEllipticCutoffSource.derivative χ (loadJet []) (loadJet [k]) a
        (fun j ↦ gradientJet j []) (fun j ↦ gradientJet j [k]) w k := by
  funext x
  simp only [cutoffSourceExpression, sumFinTwo,
    SmoothLinearExpr.directionalDerivative, SmoothLinearExpr.eval,
    atomValue, SourceAtom.next, VariableEllipticCutoffSource.derivative,
    flux, fluxDirectionalDerivative, Fin.sum_univ_two, fderiv_neg_apply]
  ring

/-- The second formal derivative also agrees with the old fixed-rank formula.
This checks the order convention: chronological `[k,l]` produces newest-first
atoms `[l,k]`. -/
theorem eval_secondDerivative_cutoffSourceExpression
    (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ) (k l : Fin 2) :
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
          [k, l] (cutoffSourceExpression χ w a)) =
      VariableEllipticCutoffSecondDerivative.secondDerivative
        χ (loadJet []) (loadJet [k]) (loadJet [l]) (loadJet [l, k]) a
        (fun j ↦ gradientJet j []) (fun j ↦ gradientJet j [k])
        (fun j ↦ gradientJet j [l]) (fun j ↦ gradientJet j [l, k]) w k l := by
  funext x
  simp only [cutoffSourceExpression, sumFinTwo,
    SmoothLinearExpr.iteratedDirectionalDerivative,
    SmoothLinearExpr.directionalDerivative, SmoothLinearExpr.eval,
    atomValue, SourceAtom.next,
    VariableEllipticCutoffSecondDerivative.secondDerivative,
    VariableEllipticCutoffSecondDerivative.fluxTermDerivative,
    flux, fluxDirectionalDerivative,
    VariableEllipticFluxSecondDerivative.fluxSecondDirectionalDerivative,
    Fin.sum_univ_two, fderiv_neg_apply]
  ring

theorem coefficientsSmooth_cutoffSourceExpression
    (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    SmoothLinearExpr.CoefficientsSmooth (cutoffSourceExpression χ w a) := by
  have hdχ (i : Fin 2) : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ χ x (w i)) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  simp only [cutoffSourceExpression, sumFinTwo,
    SmoothLinearExpr.CoefficientsSmooth]
  exact ⟨⟨hχ, trivial⟩,
    ⟨⟨(hdχ 0).neg, ⟨⟨has 0 0, trivial⟩, ⟨has 0 1, trivial⟩⟩⟩,
      ⟨(hdχ 1).neg, ⟨⟨has 1 0, trivial⟩, ⟨has 1 1, trivial⟩⟩⟩⟩⟩

/-- Every summand of the localized source has a compact smooth top-level
coefficient supported in the cutoff domain. -/
theorem coefficientsLocalized_cutoffSourceExpression
    {U : Set E} (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    SmoothLinearExpr.CoefficientsLocalized U
      (cutoffSourceExpression χ w a) := by
  have hdχ (i : Fin 2) : ContDiff ℝ ∞
      (fun x ↦ -fderiv ℝ χ x (w i)) :=
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const).neg
  have hdc (i : Fin 2) : HasCompactSupport
      (fun x ↦ -fderiv ℝ χ x (w i)) :=
    (hχc.fderiv_apply ℝ (w i)).neg
  have hdU (i : Fin 2) :
      tsupport (fun x ↦ -fderiv ℝ χ x (w i)) ⊆ U :=
    by
      change tsupport (-(fun x ↦ fderiv ℝ χ x (w i))) ⊆ U
      rw [tsupport_neg]
      exact (EuclideanClosable.tsupport_fderiv_apply_subset (w i)).trans hχU
  simp only [cutoffSourceExpression, sumFinTwo,
    SmoothLinearExpr.CoefficientsLocalized,
    SmoothLinearExpr.CoefficientsSmooth]
  exact ⟨⟨hχ, hχc, hχU, trivial⟩,
    ⟨⟨hdχ 0, hdc 0, hdU 0,
        ⟨⟨has 0 0, trivial⟩, ⟨has 0 1, trivial⟩⟩⟩,
      ⟨hdχ 1, hdc 1, hdU 1,
        ⟨⟨has 1 0, trivial⟩, ⟨has 1 1, trivial⟩⟩⟩⟩⟩

theorem atomsSatisfy_cutoffSourceExpression
    (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) :
    SmoothLinearExpr.AtomsSatisfy (fun atom ↦ atom.order ≤ 0)
      (cutoffSourceExpression χ w a) := by
  simp [cutoffSourceExpression, sumFinTwo, SmoothLinearExpr.AtomsSatisfy,
    SourceAtom.order]

/-- Formal differentiation raises the order of every occurring atom by at
most the word length. -/
theorem atomsSatisfy_iterated_order
    {expression : SourceExpr (E := E)} {n : ℕ}
    (h : SmoothLinearExpr.AtomsSatisfy (fun atom ↦ atom.order ≤ n) expression)
    (w : Fin 2 → E) (directions : List (Fin 2)) :
    SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ atom.order ≤ n + directions.length)
      (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
        directions expression) := by
  induction directions generalizing expression n with
  | nil => simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using h
  | cons q directions ih =>
      have hstep : SmoothLinearExpr.AtomsSatisfy
          (fun atom ↦ atom.order ≤ n + 1)
          (SmoothLinearExpr.directionalDerivative (SourceAtom.next q) (w q)
            expression) :=
        h.directionalDerivative (SourceAtom.next q) (w q)
          (by intro atom ha; omega)
          (by intro atom ha; simp only [SourceAtom.order_next]; omega)
      simpa [SmoothLinearExpr.iteratedDirectionalDerivative, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih hstep

/-- The arbitrary directional derivative of the localized source.  Direction
lists are chronological; source atoms themselves remain newest-first. -/
def cutoffLoadJet (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) : E → ℝ :=
  SmoothLinearExpr.eval (atomValue loadJet gradientJet)
    (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
      directions (cutoffSourceExpression χ w a))

/-- Newest-first load jet used by `equationSource`.  The underlying formal
derivative API is chronological, hence the explicit reversal. -/
def localizedLoadJet (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (atomDirections : List (Fin 2)) : E → ℝ :=
  cutoffLoadJet χ w a loadJet gradientJet atomDirections.reverse

/-- Recursive source of every differentiated equation after coefficient
localization. -/
def localizedEquationSource (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) : E → ℝ :=
  SmoothLinearExpr.eval
    (atomValue (localizedLoadJet χ w a loadJet gradientJet) gradientJet)
    (equationSource w (VariableEllipticCutoffSource.coefficient χ a) directions)

/-- Formal next derivative of the localized differentiated-equation source. -/
def localizedEquationSourceDerivative (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (loadJet : List (Fin 2) → E → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → E → ℝ)
    (directions : List (Fin 2)) (q : Fin 2) : E → ℝ :=
  SmoothLinearExpr.eval
    (atomValue (localizedLoadJet χ w a loadJet gradientJet) gradientJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q) (w q)
      (equationSource w
        (VariableEllipticCutoffSource.coefficient χ a) directions))

/-- One more weak derivative of the localized source uses only atoms through
the current finite order.  No infinite source jet is assumed. -/
theorem cutoffLoadJet_hasWeakLineDerivAtOnLocallyL2
    {U : Set E} (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (has : ∀ i j, ContDiff ℝ ∞ (a i j))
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
      (cutoffLoadJet χ w a loadJet gradientJet directions)
      (cutoffLoadJet χ w a loadJet gradientJet (directions ++ [q]))
      (w q) U := by
  let expression := SmoothLinearExpr.iteratedDirectionalDerivative
    SourceAtom.next w directions (cutoffSourceExpression χ w a)
  have hatoms : SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ atom.order ≤ directions.length) expression := by
    simpa [expression] using atomsSatisfy_iterated_order
      (atomsSatisfy_cutoffSourceExpression χ w a) w directions
  have hweakAtoms : SmoothLinearExpr.AtomsHaveWeakDerivative μ U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q) expression :=
    SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q) expression
      (hatoms.mono (by
        intro atom hatom
        cases atom with
        | load atomDirections => exact hload atomDirections hatom
        | gradient j atomDirections => exact hgradient j atomDirections hatom))
  have hstep :=
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      expression hweakAtoms
      (SmoothLinearExpr.coefficientsSmooth_iteratedDirectionalDerivative
        (coefficientsSmooth_cutoffSourceExpression χ w a hχ has)
        SourceAtom.next w directions)
  simpa only [cutoffLoadJet, expression,
    SmoothLinearExpr.iteratedDirectionalDerivative_append,
    SmoothLinearExpr.iteratedDirectionalDerivative] using hstep

/-- Local raw atoms plus a compact cutoff produce a global `L²` weak pair
for an arbitrary derivative of the localized load. -/
theorem cutoffLoadJet_globalize_step
    {U : Set E} (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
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
    MemLp (cutoffLoadJet χ w a loadJet gradientJet directions) 2 μ ∧
      MemLp (cutoffLoadJet χ w a loadJet gradientJet
        (directions ++ [q])) 2 μ ∧
      HasWeakLineDerivAt μ
        (cutoffLoadJet χ w a loadJet gradientJet directions)
        (cutoffLoadJet χ w a loadJet gradientJet (directions ++ [q]))
        (w q) := by
  let expression := SmoothLinearExpr.iteratedDirectionalDerivative
    SourceAtom.next w directions (cutoffSourceExpression χ w a)
  have hatoms : SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ atom.order ≤ directions.length) expression := by
    simpa [expression] using atomsSatisfy_iterated_order
      (atomsSatisfy_cutoffSourceExpression χ w a) w directions
  have hweakAtoms : SmoothLinearExpr.AtomsHaveWeakDerivative μ U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q) expression :=
    SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q) expression
      (hatoms.mono (by
        intro atom hatom
        cases atom with
        | load atomDirections => exact hload atomDirections hatom
        | gradient j atomDirections => exact hgradient j atomDirections hatom))
  have hglobal :=
    SmoothLinearExpr.globalize_eval_directionalDerivative_of_atoms
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      expression
      (SmoothLinearExpr.coefficientsLocalized_iteratedDirectionalDerivative
        (coefficientsLocalized_cutoffSourceExpression
          χ w a hχ hχc hχU has)
        SourceAtom.next w directions)
      hweakAtoms
  simpa only [cutoffLoadJet, expression,
    SmoothLinearExpr.iteratedDirectionalDerivative_append,
    SmoothLinearExpr.iteratedDirectionalDerivative] using hglobal

/-- Newest-first form of `cutoffLoadJet_globalize_step`.  This is the
interface used by recursive equation jets: differentiating the slot indexed
by `directions` in direction `q` produces the slot `q :: directions`. -/
theorem localizedLoadJet_globalize_step
    {U : Set E} (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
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
    MemLp (localizedLoadJet χ w a loadJet gradientJet directions) 2 μ ∧
      MemLp (localizedLoadJet χ w a loadJet gradientJet
        (q :: directions)) 2 μ ∧
      HasWeakLineDerivAt μ
        (localizedLoadJet χ w a loadJet gradientJet directions)
        (localizedLoadJet χ w a loadJet gradientJet (q :: directions))
        (w q) := by
  have hglobal := cutoffLoadJet_globalize_step
    χ w a hχ hχc hχU has loadJet gradientJet directions.reverse q
    (fun atomDirections hatom ↦ hload atomDirections (by
      rw [List.length_reverse] at hatom
      simpa using hatom))
    (fun j atomDirections hatom ↦ hgradient j atomDirections (by
      rw [List.length_reverse] at hatom
      simpa using hatom))
  simpa only [localizedLoadJet, List.reverse_cons] using hglobal

/-- Arbitrary-order cutoff-source recursion.  At equation order `n`, one
more weak derivative uses only raw load and gradient atoms through order `n`.
The cutoff commutator and all coefficient derivatives are generated
internally. -/
theorem localizedEquationSource_hasWeakLineDerivAtOnLocallyL2
    {U : Set E} (χ : E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (has : ∀ i j, ContDiff ℝ ∞ (a i j))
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
      (localizedEquationSource χ w a loadJet gradientJet directions)
      (localizedEquationSourceDerivative χ w a loadJet gradientJet directions q)
      (w q) U := by
  apply hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
    w (VariableEllipticCutoffSource.coefficient χ a)
      (VariableEllipticCutoffSource.coefficient_contDiff a hχ has)
      (localizedLoadJet χ w a loadJet gradientJet) gradientJet directions q
  · intro atomDirections hatom
    have hcut := cutoffLoadJet_hasWeakLineDerivAtOnLocallyL2
      χ w a hχ has loadJet gradientJet atomDirections.reverse q
      (fun rawDirections hraw ↦ hload rawDirections (by
        rw [List.length_reverse] at hraw
        exact hraw.trans hatom))
      (fun j rawDirections hraw ↦ hgradient j rawDirections (by
        rw [List.length_reverse] at hraw
        exact hraw.trans hatom))
    simpa only [localizedLoadJet, List.reverse_cons] using hcut
  · intro j atomDirections hatom
    exact hgradient j atomDirections hatom

end SteklovLean.VariableEllipticCutoffSourceExpression

/-- info: 'SteklovLean.VariableEllipticCutoffSourceExpression.cutoffLoadJet_hasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSourceExpression.cutoffLoadJet_hasWeakLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.VariableEllipticCutoffSourceExpression.cutoffLoadJet_globalize_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSourceExpression.cutoffLoadJet_globalize_step

/-- info: 'SteklovLean.VariableEllipticCutoffSourceExpression.localizedLoadJet_globalize_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSourceExpression.localizedLoadJet_globalize_step

/-- info: 'SteklovLean.VariableEllipticCutoffSourceExpression.localizedEquationSource_hasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSourceExpression.localizedEquationSource_hasWeakLineDerivAtOnLocallyL2
