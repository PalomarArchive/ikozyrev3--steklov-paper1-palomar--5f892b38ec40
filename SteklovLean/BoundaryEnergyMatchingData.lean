module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

/-! The energy and Green step in the paper's transversality argument. -/
noncomputable section
open scoped RealInnerProductSpace
namespace SteklovLean.BoundaryEnergyMatchingData
variable {X A H : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Matching asymptotic data between Dirichlet and free-boundary fields force
the latter boundary value to vanish, by nonnegative zero-data energy and Green.
Independence of coordinate boundary traces is a separate subsequent step. -/
theorem value_eq_zero (V N : X →ₗ[ℝ] H) (q : X →ₗ[ℝ] A)
    (om : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (hself : ∀ a, om a a = 0)
    (hgreen : ∀ x y, om (q x) (q y) = inner ℝ (V x) (N y) - inner ℝ (V y) (N x))
    (henergy : ∀ z, q z = 0 → 0 ≤ inner ℝ (V z) (N z))
    (x y : X) (hx : V x = 0) (hy : N y = -V y) (hq : q x = q y) : V y = 0 := by
  have hcross : inner ℝ (V y) (N x) = 0 := by
    have h := hgreen x y
    rw [hq, hself, hx, inner_zero_left, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  have hqsub : q (y - x) = 0 := by rw [map_sub, hq, sub_self]
  have h := henergy (y - x) hqsub
  rw [map_sub, map_sub, hx, sub_zero, hy, inner_sub_right, inner_neg_right, hcross,
    sub_zero, real_inner_self_eq_norm_sq] at h
  have hn : ‖V y‖ = 0 := by nlinarith [sq_nonneg ‖V y‖, norm_nonneg (V y)]
  exact norm_eq_zero.mp hn

end SteklovLean.BoundaryEnergyMatchingData

/-- info: 'SteklovLean.BoundaryEnergyMatchingData.value_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyMatchingData.value_eq_zero
