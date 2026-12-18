module

public import SteklovLean.FullChartPlateauJetMultiplier

@[expose] public section

/-!
# Lower-order Laplacian terms from a plateau multiplier

This file isolates the algebraic product rule needed after localizing the
flat collar Poisson lift.  Once the principal term `a Δu` is removed, the
remaining Laplacian contains only the value and first derivatives of `u`.
-/

noncomputable section

namespace SteklovLean.PlateauLaplacianResidual

open FullChartPlateauJetMultiplier
open HalfSpaceW22Extension

/-- The flat coordinate Laplacian read from an ordered two-jet. -/
def flatLaplacianJet (u : PlaneScalarJet) : ℝ :=
  u.second 0 0 + u.second 1 1

/-- The lower-order value and first-derivative energy. -/
def firstEnergy (u : PlaneScalarJet) : ℝ :=
  u.value ^ 2 + u.first 0 ^ 2 + u.first 1 ^ 2

/-- Exact product rule after subtracting the multiplier times the principal
Laplacian of the varying scalar. -/
theorem flatLaplacianJet_productJet_sub_principal (a u : PlaneScalarJet) :
    flatLaplacianJet (productJet a u) - a.value * flatLaplacianJet u =
      2 * a.first 0 * u.first 0 + 2 * a.first 1 * u.first 1 +
        (a.second 0 0 + a.second 1 1) * u.value := by
  simp only [flatLaplacianJet, productJet]
  ring

private theorem three_sq_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- If the fixed plateau has bounded first and second jet, all extra
Laplacian terms are bounded by the lower-order energy of the varying scalar. -/
theorem flatLaplacianJet_productJet_residual_sq_le
    {a u : PlaneScalarJet} {C : ℝ} (hC : 0 ≤ C)
    (ha1 : ∀ i, |a.first i| ≤ C)
    (ha2 : ∀ i j, |a.second i j| ≤ C) :
    (flatLaplacianJet (productJet a u) - a.value * flatLaplacianJet u) ^ 2 ≤
      12 * C ^ 2 * firstEnergy u := by
  rw [flatLaplacianJet_productJet_sub_principal]
  let x := 2 * a.first 0 * u.first 0
  let y := 2 * a.first 1 * u.first 1
  let z := (a.second 0 0 + a.second 1 1) * u.value
  have hx : x ^ 2 ≤ 4 * C ^ 2 * u.first 0 ^ 2 := by
    dsimp [x]
    have hsq : (a.first 0) ^ 2 ≤ C ^ 2 := by
      have habC : |C| = C := abs_of_nonneg hC
      nlinarith [sq_abs (a.first 0), sq_abs C, abs_nonneg (a.first 0), ha1 0]
    nlinarith [sq_nonneg (u.first 0), sq_nonneg C]
  have hy : y ^ 2 ≤ 4 * C ^ 2 * u.first 1 ^ 2 := by
    dsimp [y]
    have hsq : (a.first 1) ^ 2 ≤ C ^ 2 := by
      have habC : |C| = C := abs_of_nonneg hC
      nlinarith [sq_abs (a.first 1), sq_abs C, abs_nonneg (a.first 1), ha1 1]
    nlinarith [sq_nonneg (u.first 1), sq_nonneg C]
  have hzsum : |a.second 0 0 + a.second 1 1| ≤ 2 * C := by
    calc
      |a.second 0 0 + a.second 1 1| ≤
          |a.second 0 0| + |a.second 1 1| := abs_add_le _ _
      _ ≤ C + C := add_le_add (ha2 0 0) (ha2 1 1)
      _ = 2 * C := by ring
  have hz : z ^ 2 ≤ 4 * C ^ 2 * u.value ^ 2 := by
    dsimp [z]
    have hsq : (a.second 0 0 + a.second 1 1) ^ 2 ≤ (2 * C) ^ 2 := by
      have hab : |2 * C| = 2 * C := abs_of_nonneg (mul_nonneg (by norm_num) hC)
      nlinarith [sq_abs (a.second 0 0 + a.second 1 1), sq_abs (2 * C),
        abs_nonneg (a.second 0 0 + a.second 1 1)]
    nlinarith [sq_nonneg u.value, sq_nonneg C]
  have hthree := three_sq_le x y z
  dsimp [x, y, z] at hthree ⊢
  unfold firstEnergy
  nlinarith [sq_nonneg u.value, sq_nonneg (u.first 0), sq_nonneg (u.first 1),
    sq_nonneg C]

/-- Function-level form of the plateau residual estimate for classical
two-jets. -/
theorem flatLaplacianJet_classicalJet_mul_residual_sq_le
    {φ u : CoordinatePlane → ℝ} (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 2 u)
    {C : ℝ} (hC : 0 ≤ C)
    (hφ1 : ∀ x i, |(classicalJet φ x).first i| ≤ C)
    (hφ2 : ∀ x i j, |(classicalJet φ x).second i j| ≤ C)
    (x : CoordinatePlane) :
    (flatLaplacianJet (classicalJet (fun y ↦ φ y * u y) x) -
        φ x * flatLaplacianJet (classicalJet u x)) ^ 2 ≤
      12 * C ^ 2 * firstEnergy (classicalJet u x) := by
  rw [classicalJet_mul hφ hu]
  exact flatLaplacianJet_productJet_residual_sq_le hC (hφ1 x) (hφ2 x)

end SteklovLean.PlateauLaplacianResidual

section AxiomCheck

/-- info: 'SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_productJet_sub_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_productJet_sub_principal

/-- info: 'SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_productJet_residual_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_productJet_residual_sq_le

/-- info: 'SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_classicalJet_mul_residual_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlateauLaplacianResidual.flatLaplacianJet_classicalJet_mul_residual_sq_le

end AxiomCheck
