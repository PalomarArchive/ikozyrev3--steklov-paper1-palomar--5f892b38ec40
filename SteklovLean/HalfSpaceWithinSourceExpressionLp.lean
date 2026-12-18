module

public import SteklovLean.HalfSpaceWithinCoefficientJet
public import SteklovLean.VariableEllipticSourceExpression

@[expose] public section

/-!
# Closed-half-plane multiplier bounds for recursive elliptic sources

The recursive source language differentiates scalar coefficients by ordinary
Fréchet derivatives.  On the strict upper half-plane these are the finite
one-sided coefficient jets, hence compactly supported one-sided smooth
coefficients supply `L∞` multipliers at every fixed recursive order.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace SteklovLean.HalfSpaceWithinSourceExpressionLp

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open VariableEllipticDifferentiatedWeakEquation
open VariableEllipticSourceExpression
open WeakSmoothLinearExpression
open HalfSpaceWithinCoefficientJet

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- Every multiplier in the expression remains `L∞` after any finite
sequence of further coordinate derivatives. -/
def CoefficientsStable {ι : Type*} :
    SmoothLinearExpr CoordinatePlane ι → Prop
  | .atom _ => True
  | .add left right => CoefficientsStable left ∧ CoefficientsStable right
  | .smul coefficient body =>
      StableMemLpTop coefficient ∧ CoefficientsStable body

theorem coefficientsStable_directionalDerivative {ι : Type*}
    {expression : SmoothLinearExpr CoordinatePlane ι}
    (h : CoefficientsStable expression) (next : ι → ι) (q : Fin 2) :
    CoefficientsStable
      (SmoothLinearExpr.directionalDerivative next (coordinateAxis q)
        expression) := by
  induction expression with
  | atom atom => trivial
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih =>
      exact ⟨⟨h.1, ih h.2⟩, ⟨h.1.derivative q, h.2⟩⟩

theorem CoefficientsStable.memLpTop {ι : Type*}
    {expression : SmoothLinearExpr CoordinatePlane ι}
    (h : CoefficientsStable expression) :
    SmoothLinearExpr.CoefficientsMemLpTop ν expression := by
  induction expression with
  | atom atom => trivial
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | smul coefficient body ih =>
      refine ⟨?_, ih h.2⟩
      simpa [frechetJet] using h.1 []

theorem coefficientsStable_sourceCorrection
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, StableMemLpTop (a i j))
    (directions : List (Fin 2)) (q : Fin 2) :
    CoefficientsStable
      (sourceCorrection coordinateAxis a directions q) := by
  have hb (i j : Fin 2) : StableMemLpTop
      (coefficientDirectionalDerivative (coordinateAxis q) a i j) :=
    (ha i j).derivative q
  have hdb (i j : Fin 2) : StableMemLpTop
      (fun x ↦ fderiv ℝ
        (coefficientDirectionalDerivative (coordinateAxis q) a i j) x
          (coordinateAxis i)) :=
    (hb i j).derivative i
  simp only [sourceCorrection, sumFinTwo, CoefficientsStable]
  exact ⟨stableMemLpTop_const (-1),
    ⟨⟨⟨hb 0 0, trivial⟩, ⟨hdb 0 0, trivial⟩⟩,
      ⟨⟨hb 0 1, trivial⟩, ⟨hdb 0 1, trivial⟩⟩⟩,
    ⟨⟨⟨hb 1 0, trivial⟩, ⟨hdb 1 0, trivial⟩⟩,
      ⟨⟨hb 1 1, trivial⟩, ⟨hdb 1 1, trivial⟩⟩⟩⟩

theorem coefficientsStable_equationSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, StableMemLpTop (a i j))
    (directions : List (Fin 2)) :
    CoefficientsStable
      (equationSource coordinateAxis a directions) := by
  induction directions with
  | nil => trivial
  | cons q directions ih =>
      exact ⟨
        coefficientsStable_directionalDerivative ih (SourceAtom.next q) q,
        ⟨stableMemLpTop_const (-1),
          coefficientsStable_sourceCorrection a ha directions q⟩⟩

/-- All multipliers in a recursive source are `L∞` on the closed upper
half-plane. -/
theorem coefficientsMemLpTop_equationSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (directions : List (Fin 2)) :
    SmoothLinearExpr.CoefficientsMemLpTop ν
      (equationSource coordinateAxis a directions) :=
  (coefficientsStable_equationSource a
    (fun i j ↦ stableMemLpTop_of_contDiffOn_compact (has i j) (hac i j))
    directions).memLpTop

/-- The multipliers created by one further formal source derivative satisfy
the same closed-half-plane `L∞` bounds. -/
theorem coefficientsMemLpTop_directionalDerivative_equationSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (directions : List (Fin 2)) (q : Fin 2) :
    SmoothLinearExpr.CoefficientsMemLpTop ν
      (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
        (coordinateAxis q) (equationSource coordinateAxis a directions)) :=
  (coefficientsStable_directionalDerivative
    (coefficientsStable_equationSource a
      (fun i j ↦ stableMemLpTop_of_contDiffOn_compact (has i j) (hac i j))
      directions)
    (SourceAtom.next q) q).memLpTop

end SteklovLean.HalfSpaceWithinSourceExpressionLp

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceWithinSourceExpressionLp.coefficientsMemLpTop_directionalDerivative_equationSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinSourceExpressionLp.coefficientsMemLpTop_directionalDerivative_equationSource

end AxiomCheck
