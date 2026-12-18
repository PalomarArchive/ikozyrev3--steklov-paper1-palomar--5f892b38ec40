module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.MatrixEnergyAbsorption

/-- The squared matrix action is bounded by its squared entries times the
squared vector length. No symmetry or positivity is needed. -/
theorem matrix_sq (a : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    (∑ i : Fin 2, (∑ j : Fin 2, a i j * x j)^2) ≤
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2) * (∑ j : Fin 2, (x j)^2) := by
  have h (i : Fin 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a i) x
  have hh := add_le_add (h 0) (h 1)
  simpa only [Fin.sum_univ_two, add_mul] using hh

/-- Pointwise absorption for the exact principal and error integrand. The
right side contains only the error vector and cutoff vector, not the unknown
principal vector. This algebraic estimate is independent of a difference step. -/
theorem lower (a : Fin 2 → Fin 2 → ℝ) (X D e : Fin 2 → ℝ)
    (κ η : ℝ) (hκ : 0 < κ) (hη : η^2 ≤ 1)
    (hell : κ * (∑ i : Fin 2, (X i)^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, X i * a i j * X j) :
    κ^2 * (∑ i : Fin 2, (X i)^2) ≤
      2*κ * (∑ i : Fin 2, (X i + D i) * ((∑ j : Fin 2, a i j * X j) + η * e i)) +
      (2+κ) * (∑ i : Fin 2, (e i)^2) +
      (2*(∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2)+κ) * (∑ i : Fin 2, (D i)^2) := by
  let Z : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, a j i * D j
  let Y : Fin 2 → ℝ := fun i ↦ η * e i + Z i
  have hz : (∑ i : Fin 2, (Z i)^2) ≤
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2) * (∑ i : Fin 2, (D i)^2) := by
    have hh := matrix_sq (fun i j ↦ a j i) D
    convert hh using 1 <;> (simp only [Z, Fin.sum_univ_two]; ring)
  have hyi (i : Fin 2) : (Y i)^2 ≤ 2*(e i)^2 + 2*(Z i)^2 := by
    have hh := mul_le_mul_of_nonneg_right hη (sq_nonneg (e i))
    dsimp only [Y]
    nlinarith [sq_nonneg (η * e i - Z i)]
  have hy : (∑ i : Fin 2, (Y i)^2) ≤ 2*(∑ i : Fin 2, (e i)^2) +
      2*(∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2)*(∑ i : Fin 2, (D i)^2) := by
    have hh := add_le_add (hyi 0) (hyi 1)
    simp only [Fin.sum_univ_two] at hh hz ⊢
    linarith
  have hcross : -(∑ i : Fin 2, (Y i)^2) ≤
      κ^2*(∑ i : Fin 2, (X i)^2) + 2*κ*(∑ i : Fin 2, X i * Y i) := by
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (κ*X 0 + Y 0), sq_nonneg (κ*X 1 + Y 1)]
  have hlast_i (i : Fin 2) : -((D i)^2 + (e i)^2) ≤ 2*η*D i*e i := by
    have hh := mul_le_mul_of_nonneg_right hη (sq_nonneg (e i))
    nlinarith [sq_nonneg (D i + η*e i)]
  have hlast : -(∑ i : Fin 2, (D i)^2) - (∑ i : Fin 2, (e i)^2) ≤
      2*η*(∑ i : Fin 2, D i * e i) := by
    have hh := add_le_add (hlast_i 0) (hlast_i 1)
    simp only [Fin.sum_univ_two] at hh ⊢
    linarith
  have he : (∑ i : Fin 2, (X i + D i) * ((∑ j : Fin 2, a i j * X j) + η*e i)) =
      (∑ i : Fin 2, ∑ j : Fin 2, X i*a i j*X j) +
      (∑ i : Fin 2, X i*Y i) + η*(∑ i : Fin 2, D i*e i) := by
    simp only [Y, Z, Fin.sum_univ_two]
    ring
  have hp := mul_le_mul_of_nonneg_left hell (show 0 ≤ 2*κ by positivity)
  have hl := mul_le_mul_of_nonneg_left hlast hκ.le
  rw [he]
  nlinarith

/-- Explicit absorption for the squared-cutoff difference energy integrand.
The error constants depend only on squared matrix entries, ellipticity and
cutoff derivatives. They do not depend on the principal difference vector. -/
theorem localized (a b : Fin 2 → Fin 2 → ℝ) (ξ g d : Fin 2 → ℝ)
    (κ η s : ℝ) (hκ : 0 < κ) (hη : η^2 ≤ 1)
    (hell : κ * (∑ i : Fin 2, (ξ i)^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, ξ i*a i j*ξ j) :
    κ^2 * η^2 * (∑ i : Fin 2, (ξ i)^2) ≤
      2*κ * (∑ i : Fin 2, (η^2*ξ i + 2*η*d i*s) *
        ((∑ j : Fin 2, a i j*ξ j) + (∑ j : Fin 2, b i j*g j))) +
      (2+κ)*(∑ i : Fin 2, ∑ j : Fin 2, (b i j)^2)*(∑ i : Fin 2, (g i)^2) +
      (2*(∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2)+κ)*4*s^2*(∑ i : Fin 2, (d i)^2) := by
  let X : Fin 2 → ℝ := fun i ↦ η*ξ i
  let D : Fin 2 → ℝ := fun i ↦ 2*d i*s
  let e : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, b i j*g j
  have hx : (∑ i : Fin 2, (X i)^2) = η^2*(∑ i : Fin 2, (ξ i)^2) := by
    simp only [X, Fin.sum_univ_two]; ring
  have hd : (∑ i : Fin 2, (D i)^2) = 4*s^2*(∑ i : Fin 2, (d i)^2) := by
    simp only [D, Fin.sum_univ_two]; ring
  have hq : (∑ i : Fin 2, ∑ j : Fin 2, X i*a i j*X j) =
      η^2*(∑ i : Fin 2, ∑ j : Fin 2, ξ i*a i j*ξ j) := by
    simp only [X, Fin.sum_univ_two]; ring
  have hellX : κ*(∑ i : Fin 2, (X i)^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, X i*a i j*X j := by
    rw [hx, hq]
    nlinarith [mul_le_mul_of_nonneg_left hell (sq_nonneg η)]
  have he : (∑ i : Fin 2, (X i+D i)*((∑ j : Fin 2, a i j*X j)+η*e i)) =
      ∑ i : Fin 2, (η^2*ξ i + 2*η*d i*s) *
        ((∑ j : Fin 2, a i j*ξ j) + (∑ j : Fin 2, b i j*g j)) := by
    simp only [X, D, e, Fin.sum_univ_two]; ring
  have hl := lower a X D e κ η hκ hη hellX
  rw [hx, hd, he] at hl
  have hb := mul_le_mul_of_nonneg_left (matrix_sq b g) (show 0 ≤ 2+κ by linarith)
  change (2+κ)*(∑ i : Fin 2, (e i)^2) ≤ _ at hb
  nlinarith [hl, hb]

end SteklovLean.MatrixEnergyAbsorption

/-- info: 'SteklovLean.MatrixEnergyAbsorption.matrix_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MatrixEnergyAbsorption.matrix_sq

/-- info: 'SteklovLean.MatrixEnergyAbsorption.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MatrixEnergyAbsorption.lower

/-- info: 'SteklovLean.MatrixEnergyAbsorption.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MatrixEnergyAbsorption.localized
