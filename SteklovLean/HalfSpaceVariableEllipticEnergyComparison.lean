module

public import SteklovLean.HalfSpaceDirichletDifference
public import SteklovLean.MatrixEnergyAbsorption
public import SteklovLean.CutoffSourceAbsorption
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# Pointwise boundary energy comparison for a variable principal flux

The tangential difference of `a J` splits exactly into a shifted principal
matrix acting on `ΔJ` and the coefficient difference acting on `J`.  The
generic matrix absorption lemma then gives the pointwise comparison consumed
by the half-space boundary energy cycle.
-/

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceVariableEllipticEnergyComparison

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceTangentialTranslation HalfSpaceDirichletDifference
open VariableEllipticWeakDivergence

/-- Exact tangential difference expansion of a coordinate matrix flux. -/
theorem flux_difference
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2)
    (s : ℝ) (x : CoordinatePlane) :
    difference (flux a J i) s x =
      ∑ j : Fin 2,
        (a i j (tangentShift s x) * difference (J j) s x +
          difference (a i j) s x * J j x) := by
  simp only [difference, flux, Fin.sum_univ_two]
  ring

/-- Pointwise coercive comparison for the principal variable flux.  All
hypotheses are literal coefficient bounds at the point and its tangential
translate; no weak derivative or target regularity is assumed. -/
theorem comparison
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (f : CoordinatePlane → ℝ)
    (κ A B D s : ℝ) (hκ : 0 < κ) (hA : 0 ≤ A)
    (x : CoordinatePlane) (hηsq : (η x) ^ 2 ≤ 1)
    (hell : κ * (∑ i : Fin 2, (difference (J i) s x) ^ 2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        difference (J i) s x * a i j (tangentShift s x) *
          difference (J j) s x)
    (haB : (∑ i : Fin 2, ∑ j : Fin 2,
      (a i j (tangentShift s x)) ^ 2) ≤ A)
    (hbB : (∑ i : Fin 2, ∑ j : Fin 2,
      (difference (a i j) s x) ^ 2) ≤ B)
    (hdB : (∑ i : Fin 2,
      (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D) :
    κ ^ 2 * ((η x) ^ 2 *
      ∑ i : Fin 2, (difference (J i) s x) ^ 2) ≤
      2 * κ * (∑ i : Fin 2, difference (flux a J i) s x *
        ((η x) ^ 2 * difference (J i) s x +
          fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
            difference f s x)) +
      (2 + κ) * B * (∑ i : Fin 2, (J i x) ^ 2) +
        (2 * A + κ) * 4 * D * (difference f s x) ^ 2 := by
  have he := MatrixEnergyAbsorption.localized
    (fun i j ↦ a i j (tangentShift s x))
    (fun i j ↦ difference (a i j) s x)
    (fun i ↦ difference (J i) s x) (fun i ↦ J i x)
    (fun i ↦ fderiv ℝ η x (coordinateAxis i))
    κ (η x) (difference f s x) hκ hηsq hell
  have heB := mul_le_mul_of_nonneg_left hbB
    (show 0 ≤ (2 + κ) * (∑ i : Fin 2, (J i x) ^ 2) by positivity)
  have heA := mul_le_mul_of_nonneg_right
    (show 2 * (∑ i : Fin 2, ∑ j : Fin 2,
        (a i j (tangentShift s x)) ^ 2) + κ ≤ 2 * A + κ by
      linarith)
    (show 0 ≤ 4 * (difference f s x) ^ 2 *
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) by positivity)
  have heD := mul_le_mul_of_nonneg_left hdB
    (show 0 ≤ (2 * A + κ) * 4 * (difference f s x) ^ 2 by positivity)
  simp only [CutoffSourceAbsorption.derivative_square η
    (hη.differentiable one_ne_zero)]
  simp_rw [flux_difference a J]
  simp only [Fin.sum_univ_two] at he heB heA heD ⊢
  nlinarith [he, heB, heA, heD]

end SteklovLean.HalfSpaceVariableEllipticEnergyComparison

/-- info: 'SteklovLean.HalfSpaceVariableEllipticEnergyComparison.flux_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticEnergyComparison.flux_difference

/-- info: 'SteklovLean.HalfSpaceVariableEllipticEnergyComparison.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticEnergyComparison.comparison
