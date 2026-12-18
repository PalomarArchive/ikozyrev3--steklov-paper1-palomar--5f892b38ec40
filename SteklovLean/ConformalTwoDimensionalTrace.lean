module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Metric contraction in conformal two-dimensional coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped RealInnerProductSpace BigOperators
namespace SteklovLean.ConformalTwoDimensionalTrace
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For any orthonormal two-frame in a conformal metric, the coordinate
square sums agree and the mixed sum vanishes. -/
theorem coordinate_sums (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : V ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ) (ha : 0 < a)
    (hmetric : ∀ v w, inner ℝ v w = a*(c v 0*c w 0+c v 1*c w 1)) :
    (c (b 0) 0)^2+(c (b 1) 0)^2 = (c (b 0) 1)^2+(c (b 1) 1)^2 ∧
      c (b 0) 0*c (b 0) 1+c (b 1) 0*c (b 1) 1 = 0 := by
  let e0 := c.symm ![1,0]
  let e1 := c.symm ![0,1]
  have h0 := b.sum_inner_mul_inner e0 e0
  have h1 := b.sum_inner_mul_inner e1 e1
  have hx := b.sum_inner_mul_inner e0 e1
  simp_rw [hmetric] at h0 h1 hx
  simp [Fin.sum_univ_two, e0, e1] at h0 h1 hx
  have hu : a^2*((c (b 0) 0)^2+(c (b 1) 0)^2) = a := by nlinarith [h0]
  have hv : a^2*((c (b 0) 1)^2+(c (b 1) 1)^2) = a := by nlinarith [h1]
  have hc : a^2*(c (b 0) 0*c (b 0) 1+c (b 1) 0*c (b 1) 1) = 0 := by nlinarith [hx]
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 ha.ne') (hu.trans hv.symm),
    (mul_eq_zero.mp hc).resolve_left (pow_ne_zero 2 ha.ne')⟩

/-- A vector-valued bilinear form whose coordinate diagonals cancel has
zero contraction in every orthonormal basis for the conformal metric. -/
theorem trace_eq_zero (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : V ≃ₗ[ℝ] (Fin 2 → ℝ)) (a : ℝ) (ha : 0 < a)
    (hmetric : ∀ v w, inner ℝ v w = a*(c v 0*c w 0+c v 1*c w 1))
    (B : V →L[ℝ] V →L[ℝ] W)
    (hdiag : B (c.symm ![1,0]) (c.symm ![1,0]) +
      B (c.symm ![0,1]) (c.symm ![0,1]) = 0) :
    ∑ i : Fin 2, B (b i) (b i) = 0 := by
  let e0 := c.symm ![1,0]
  let e1 := c.symm ![0,1]
  have hvec (v : V) : v = c v 0 • e0+c v 1 • e1 := by
    apply c.injective
    ext i
    fin_cases i <;> simp [e0,e1]
  obtain ⟨hsq,hcross⟩ := coordinate_sums b c a ha hmetric
  have hsum : B (b 0) (b 0)+B (b 1) (b 1) =
      ((c (b 0) 0)^2+(c (b 1) 0)^2) • B e0 e0 +
      (c (b 0) 0*c (b 0) 1+c (b 1) 0*c (b 1) 1) • (B e0 e1+B e1 e0) +
      ((c (b 0) 1)^2+(c (b 1) 1)^2) • B e1 e1 := by
    conv_lhs => rw [hvec (b 0), hvec (b 1)]
    simp only [map_add, map_smul, add_apply, smul_apply]
    module
  rw [Fin.sum_univ_two, hsum, hsq, hcross, zero_smul, add_zero,
    ← smul_add, hdiag, smul_zero]

end SteklovLean.ConformalTwoDimensionalTrace

/-- info: 'SteklovLean.ConformalTwoDimensionalTrace.coordinate_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalTwoDimensionalTrace.coordinate_sums

/-- info: 'SteklovLean.ConformalTwoDimensionalTrace.trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalTwoDimensionalTrace.trace_eq_zero
