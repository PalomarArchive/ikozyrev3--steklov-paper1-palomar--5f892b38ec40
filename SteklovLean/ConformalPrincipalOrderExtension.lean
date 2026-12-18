module

public import SteklovLean.ConformalVariableOrderPunctureAdmissibility

@[expose] public section

/-! # Extending a principal vector by zero higher-frequency pairs -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace SteklovLean.ConformalPrincipalOrderExtension
open HigherOrderPuncturePrincipalParts HigherOrderPunctureCoefficientUniqueness

def pad (N : ℕ) (c : Fin (2*N+1) → ℝ) : Fin (2*(N+1)+1) → ℝ :=
  fun i => if hi : i.val < 2*N+1 then c ⟨i.val, hi⟩ else 0

theorem pad_top_real (N : ℕ) (c : Fin (2*N+1) → ℝ) :
    pad N c (realIndex (Fin.last N)) = 0 := by
  have h : ¬(realIndex (Fin.last N)).val < 2*N+1 := by
    change ¬ 2*N+1 < 2*N+1
    omega
  simp only [pad, dite_eq_right h]

theorem pad_top_imaginary (N : ℕ) (c : Fin (2*N+1) → ℝ) :
    pad N c (imaginaryIndex (Fin.last N)) = 0 := by
  have h : ¬(imaginaryIndex (Fin.last N)).val < 2*N+1 := by
    change ¬ 2*N+2 < 2*N+1
    omega
  simp only [pad, dite_eq_right h]

theorem dropTop_pad (N : ℕ) (c : Fin (2*N+1) → ℝ) : dropTop N (pad N c) = c := by
  funext i
  dsimp only [dropTop, pad]
  rw [dite_eq_left i.isLt]

theorem principalPart_pad (N : ℕ) (c : Fin (2*N+1) → ℝ) :
    principalPart (N+1) (pad N c) = principalPart N c := by
  rw [principalPart_succ_eq_dropTop N (pad N c) (pad_top_real N c) (pad_top_imaginary N c),
    dropTop_pad]

/-- Extend by any number of whole frequency pairs. -/
def extendBy (N : ℕ) (c : Fin (2*N+1) → ℝ) :
    (d : ℕ) → Fin (2*(N+d)+1) → ℝ
  | 0 => c
  | d+1 => pad (N+d) (extendBy N c d)

theorem principalPart_extendBy (N : ℕ) (c : Fin (2*N+1) → ℝ) (d : ℕ) :
    principalPart (N+d) (extendBy N c d) = principalPart N c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change principalPart (N+d+1) (pad (N+d) (extendBy N c d)) = _
    rw [principalPart_pad, ih]

theorem extendBy_above (N : ℕ) (c : Fin (2*N+1) → ℝ) (d : ℕ)
    (i : Fin (2*(N+d)+1)) (hi : 2*N+1 ≤ i.val) : extendBy N c d i = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    change pad (N+d) (extendBy N c d) i = 0
    unfold pad
    split_ifs with h
    · exact ih ⟨i.val, h⟩ hi
    · rfl

/-- A bounded remainder stays the same after zero extension. -/
theorem boundedRemainder_extendBy (N : ℕ) (c : Fin (2*N+1) → ℝ) (d : ℕ)
    (R M : ℝ) (u : ℂ → ℝ)
    (hu : ∀ z ∈ ball (0 : ℂ) R \ {0}, |u z - principalPart N c z| ≤ M) :
    ∀ z ∈ ball (0 : ℂ) R \ {0}, |u z - principalPart (N+d) (extendBy N c d) z| ≤ M := by
  rw [principalPart_extendBy]
  exact hu

/-- A nonzero coefficient above the proposed order excludes a smaller
bounded-remainder representation of the same function. -/
theorem no_lower_order (N d : ℕ) (R : ℝ) (hR : 0 < R) (u : ℂ → ℝ)
    (b : Fin (2*(N+d)+1) → ℝ)
    (hb : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) R \ {0},
      |u z - principalPart (N+d) b z| ≤ M)
    (i : Fin (2*(N+d)+1)) (hi : 2*N+1 ≤ i.val) (hne : b i ≠ 0) :
    ¬ ∃ c : Fin (2*N+1) → ℝ, ∃ M : ℝ,
      ∀ z ∈ ball (0 : ℂ) R \ {0}, |u z - principalPart N c z| ≤ M := by
  rintro ⟨c, M, hc⟩
  obtain ⟨B, hb⟩ := hb
  have heq := coefficients_unique_of_bounded_remainders
    (N+d) (extendBy N c d) b hR
    (boundedRemainder_extendBy N c d R M u hc) hb
  exact hne ((congrFun heq i).symm.trans (extendBy_above N c d i hi))

end SteklovLean.ConformalPrincipalOrderExtension

/-- info: 'SteklovLean.ConformalPrincipalOrderExtension.principalPart_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrincipalOrderExtension.principalPart_pad

/-- info: 'SteklovLean.ConformalPrincipalOrderExtension.principalPart_extendBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrincipalOrderExtension.principalPart_extendBy

/-- info: 'SteklovLean.ConformalPrincipalOrderExtension.extendBy_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrincipalOrderExtension.extendBy_above

/-- info: 'SteklovLean.ConformalPrincipalOrderExtension.boundedRemainder_extendBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrincipalOrderExtension.boundedRemainder_extendBy

/-- info: 'SteklovLean.ConformalPrincipalOrderExtension.no_lower_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrincipalOrderExtension.no_lower_order
