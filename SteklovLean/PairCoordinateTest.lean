module

public import SteklovLean.BasisPairJacobian
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
open Set Module
open scoped ContDiff Topology
namespace SteklovLean.PairCoordinateTest
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)

/-- Pulling a pair-coordinate test through the original basis comparison
preserves its C2 regularity. -/
theorem regular {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (φ ∘ BasisPairJacobian.toPair b) :=
  hφ.comp (BasisPairJacobian.toPair b).contDiff

/-- The same exact linear coordinate change preserves compact support. -/
theorem compact {φ : (ℝ × ℝ) → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ BasisPairJacobian.toPair b) :=
  hc.comp_homeomorph (BasisPairJacobian.toPair b).toHomeomorph

/-- Interior support placement is preserved without enlarging the support. -/
theorem support {φ : (ℝ × ℝ) → ℝ} {U : Set E}
    (hU : tsupport φ ⊆ BasisPairJacobian.toPair b '' U) :
    tsupport (φ ∘ BasisPairJacobian.toPair b) ⊆ U := by
  intro x hx
  obtain ⟨z, hz, he⟩ := hU ((tsupport_comp_subset_preimage φ
    (BasisPairJacobian.toPair b).continuous) hx)
  exact (BasisPairJacobian.toPair b).injective he ▸ hz

/-- Derivatives in the original basis are precisely the two actual pair
partial derivatives, with no scaling or rotation coefficient omitted. -/
theorem derivative {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ × ℝ) (i : Fin 2) :
    fderiv ℝ (φ ∘ BasisPairJacobian.toPair b) ((BasisPairJacobian.toPair b).symm y) (b i) =
      fderiv ℝ φ y (if i = 0 then (1, 0) else (0, 1)) := by
  rw [fderiv_comp _ (hφ.differentiable (by norm_num) _)
    (BasisPairJacobian.toPair b).differentiableAt,
    (BasisPairJacobian.toPair b).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  fin_cases i <;> simp [BasisPairJacobian.toPair_apply]

end SteklovLean.PairCoordinateTest

/-- info: 'SteklovLean.PairCoordinateTest.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairCoordinateTest.regular

/-- info: 'SteklovLean.PairCoordinateTest.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairCoordinateTest.compact

/-- info: 'SteklovLean.PairCoordinateTest.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairCoordinateTest.support

/-- info: 'SteklovLean.PairCoordinateTest.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairCoordinateTest.derivative
