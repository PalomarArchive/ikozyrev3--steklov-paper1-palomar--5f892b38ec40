module

public import SteklovLean.PlaneDifferenceIntegration

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.PlaneFluxDifferenceExpansion
open PlaneDifferenceIntegration

/-- The difference of a matrix flux separates the shifted principal coefficient
and the coefficient difference, with the original undifferentiated gradient. -/
theorem flux (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (g : Fin 2 → ℝ × ℝ → ℝ)
    (i : Fin 2) (v : ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) :
    quotient (fun y ↦ ∑ j : Fin 2, a i j y * g j y) v h x =
      ∑ j : Fin 2, (a i j (x + h • v) * quotient (g j) v h x +
        quotient (a i j) v h x * g j x) := by
  simp only [Fin.sum_univ_two, quotient]
  ring

/-- Exact energy integrand decomposition into the principal quadratic form,
the coefficient error and the cutoff error. It holds for rough readings and
all signed steps; no differentiability or target estimate is assumed. -/
theorem energy (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (g : Fin 2 → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (ψ : ℝ) (dψ : Fin 2 → ℝ) (v : ℝ × ℝ) (h : ℝ) (x : ℝ × ℝ) :
    (∑ i : Fin 2, (ψ * quotient (g i) v h x + dψ i * quotient f v h x) *
      quotient (fun y ↦ ∑ j : Fin 2, a i j y * g j y) v h x) =
      ψ * (∑ i : Fin 2, ∑ j : Fin 2,
        quotient (g i) v h x * a i j (x + h • v) * quotient (g j) v h x) +
      ψ * (∑ i : Fin 2, ∑ j : Fin 2,
        quotient (g i) v h x * quotient (a i j) v h x * g j x) +
      ∑ i : Fin 2, dψ i * quotient f v h x *
        quotient (fun y ↦ ∑ j : Fin 2, a i j y * g j y) v h x := by
  simp_rw [flux]
  simp only [Fin.sum_univ_two]
  ring

end SteklovLean.PlaneFluxDifferenceExpansion

/-- info: 'SteklovLean.PlaneFluxDifferenceExpansion.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFluxDifferenceExpansion.flux

/-- info: 'SteklovLean.PlaneFluxDifferenceExpansion.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFluxDifferenceExpansion.energy
