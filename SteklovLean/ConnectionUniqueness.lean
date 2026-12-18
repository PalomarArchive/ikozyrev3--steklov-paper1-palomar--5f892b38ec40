module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace SteklovLean.ConnectionUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bilinear difference tensor that is symmetric in its two inputs and metric-skew in its
value index vanishes. This is the fibrewise algebra behind uniqueness of a metric-compatible,
torsion-free connection. -/
theorem bilinear_eq_zero_of_symm_metricSkew (A : E → E → E)
    (hsymm : ∀ x y, A x y = A y x)
    (hskew : ∀ x y z, inner ℝ (A x y) z = - inner ℝ (A x z) y) :
    ∀ x y, A x y = 0 := by
  intro x y
  have hscalar : ∀ z, inner ℝ (A x y) z = 0 := by
    intro z
    have hchain : inner ℝ (A x y) z = - inner ℝ (A x y) z := by
      calc
        inner ℝ (A x y) z = - inner ℝ (A x z) y := hskew x y z
        _ = - inner ℝ (A z x) y := by rw [hsymm x z]
        _ = inner ℝ (A z y) x := by rw [hskew z x y]; ring
        _ = inner ℝ (A y z) x := by rw [hsymm z y]
        _ = - inner ℝ (A y x) z := hskew y z x
        _ = - inner ℝ (A x y) z := by rw [hsymm y x]
    linarith
  exact inner_self_eq_zero.mp (hscalar (A x y))

end SteklovLean.ConnectionUniqueness

section AxiomCheck

/-- info: 'SteklovLean.ConnectionUniqueness.bilinear_eq_zero_of_symm_metricSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectionUniqueness.bilinear_eq_zero_of_symm_metricSkew

end AxiomCheck
