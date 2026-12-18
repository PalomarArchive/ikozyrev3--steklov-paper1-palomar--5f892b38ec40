module

public import SteklovLean.PuncturePrincipalParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import SteklovLean.ConformalVariableOrderAsymptoticData

@[expose] public section

/-!
# Puncture principal parts of arbitrary order

The conformal paper allows a separate order `N_l` on each end.  This file
extends the existing order-one puncture model to the exact family

`-log |z|, Re(z⁻ʲ), Im(z⁻ʲ)` for `1 ≤ j ≤ N`.

The coefficient indices are literally `0, 2*j+1, 2*j+2`, so they agree with
the paper's `Fin (2*N+1)` blocks and with
`ConformalVariableOrderAsymptoticData.Coefficients`.
-/

noncomputable section

open InnerProductSpace Laplacian

namespace SteklovLean.HigherOrderPuncturePrincipalParts

/-- The paper index `2j-1` when the zero-based Lean frequency is `j`. -/
def realIndex {N : ℕ} (j : Fin N) : Fin (2 * N + 1) :=
  ⟨2 * j.1 + 1, by omega⟩

/-- The paper index `2j` when the zero-based Lean frequency is `j`. -/
def imaginaryIndex {N : ℕ} (j : Fin N) : Fin (2 * N + 1) :=
  ⟨2 * j.1 + 2, by omega⟩

/-- The complex pole `z⁻ʲ`, represented without integer powers. -/
def complexPole (j : ℕ) (z : ℂ) : ℂ := (z ^ j)⁻¹

/-- The real part of the order-`j` pole. -/
def realPole (j : ℕ) (z : ℂ) : ℝ := (complexPole j z).re

/-- The imaginary part of the order-`j` pole. -/
def imaginaryPole (j : ℕ) (z : ℂ) : ℝ := (complexPole j z).im

/-- The exact principal part of order `N`, with the paper's coefficient
ordering `c₀, c₁, c₂, …, c₂N`. -/
def principalPart (N : ℕ) (c : Fin (2 * N + 1) → ℝ) (z : ℂ) : ℝ :=
  c 0 * PuncturePrincipalParts.logarithmic z +
    ∑ j : Fin N, (
      c (realIndex j) * realPole (j.1 + 1) z +
        c (imaginaryIndex j) * imaginaryPole (j.1 + 1) z)

theorem harmonicAt_realPole (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (realPole j) z := by
  have h : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ j)⁻¹) z :=
    (analyticAt_id.pow j).inv (pow_ne_zero j hz)
  change HarmonicAt (fun w : ℂ ↦ ((w ^ j)⁻¹).re) z
  exact h.harmonicAt_re

theorem harmonicAt_imaginaryPole (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (imaginaryPole j) z := by
  have h : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ j)⁻¹) z :=
    (analyticAt_id.pow j).inv (pow_ne_zero j hz)
  change HarmonicAt (fun w : ℂ ↦ ((w ^ j)⁻¹).im) z
  exact h.harmonicAt_im

/-- Every arbitrary-order principal part is smooth to all orders away from
the puncture.  This is stronger than the `C²` regularity bundled into
`HarmonicAt` and is needed for the literal cutoff construction. -/
theorem contDiffAt_principalPart_top (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (principalPart N c) z := by
  have hlog : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      PuncturePrincipalParts.logarithmic z := by
    exact ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)).neg
  have hpole (j : ℕ) : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (complexPole j) z := by
    have hpow : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
        (fun w : ℂ ↦ w ^ j) z :=
      (contDiff_id.pow j).contDiffAt
    exact hpow.inv (pow_ne_zero j hz)
  have hre (j : ℕ) : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (realPole j) z := by
    have h := Complex.reCLM.contDiff.contDiffAt.comp z (hpole j)
    change ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (fun w ↦ (complexPole j w).re) z
    exact h
  have him (j : ℕ) : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (imaginaryPole j) z := by
    have h := Complex.imCLM.contDiff.contDiffAt.comp z (hpole j)
    change ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (fun w ↦ (complexPole j w).im) z
    exact h
  have hsum : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (fun w ↦ ∑ j : Fin N,
        (c (realIndex j) * realPole (j.1 + 1) w +
          c (imaginaryIndex j) * imaginaryPole (j.1 + 1) w)) z := by
    apply ContDiffAt.sum
    intro j _
    exact ((hre (j.1 + 1)).const_smul (c (realIndex j))).add
      ((him (j.1 + 1)).const_smul (c (imaginaryIndex j)))
  change ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
    (fun w ↦ c 0 * PuncturePrincipalParts.logarithmic w +
      ∑ j : Fin N,
        (c (realIndex j) * realPole (j.1 + 1) w +
          c (imaginaryIndex j) * imaginaryPole (j.1 + 1) w)) z
  exact (hlog.const_smul (c 0)).add hsum

/-- In the puncture coordinate `z = exp (-(t + iθ))`, an order-`j`
complex pole is the ordinary growing cylinder mode `exp (j(t+iθ))`. -/
theorem complexPole_punctureExp (j : ℕ) (t θ : ℝ) :
    complexPole j
        (HuberOssermanBridge.punctureExp
          (PuncturePrincipalParts.cylinderPoint t θ)) =
      Complex.exp ((j : ℂ) * PuncturePrincipalParts.cylinderPoint t θ) := by
  rw [complexPole, ← inv_pow, PuncturePrincipalParts.inv_punctureExp,
    ← Complex.exp_nat_mul]

/-- Exact real growing-mode reading of an arbitrary-order pole. -/
theorem realPole_punctureExp (j : ℕ) (t θ : ℝ) :
    realPole j
        (HuberOssermanBridge.punctureExp
          (PuncturePrincipalParts.cylinderPoint t θ)) =
      Real.exp ((j : ℝ) * t) * Real.cos ((j : ℝ) * θ) := by
  rw [realPole, complexPole_punctureExp, Complex.exp_re]
  simp [PuncturePrincipalParts.cylinderPoint]

/-- Exact imaginary growing-mode reading of an arbitrary-order pole. -/
theorem imaginaryPole_punctureExp (j : ℕ) (t θ : ℝ) :
    imaginaryPole j
        (HuberOssermanBridge.punctureExp
          (PuncturePrincipalParts.cylinderPoint t θ)) =
      Real.exp ((j : ℝ) * t) * Real.sin ((j : ℝ) * θ) := by
  rw [imaginaryPole, complexPole_punctureExp, Complex.exp_im]
  simp [PuncturePrincipalParts.cylinderPoint]

private theorem harmonicAt_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ → ℝ) {z : ℂ}
    (h : ∀ i ∈ s, HarmonicAt (f i) z) :
    HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  induction s using Finset.induction_on with
  | empty => simpa using (harmonicAt_const (x := z) (0 : ℝ))
  | @insert a s ha ih =>
      have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) =
          f a + fun w ↦ ∑ i ∈ s, f i w := by
        funext w
        simp [ha]
      rw [hfun]
      exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))

/-- Every principal part of arbitrary finite order is harmonic away from the
puncture. -/
theorem harmonicAt_principalPart (N : ℕ) (c : Fin (2 * N + 1) → ℝ)
    {z : ℂ} (hz : z ≠ 0) : HarmonicAt (principalPart N c) z := by
  let mode : Fin N → ℂ → ℝ := fun j w ↦
    c (realIndex j) * realPole (j.1 + 1) w +
      c (imaginaryIndex j) * imaginaryPole (j.1 + 1) w
  have hmode : ∀ j, HarmonicAt (mode j) z := by
    intro j
    change HarmonicAt
      (c (realIndex j) • realPole (j.1 + 1) +
        c (imaginaryIndex j) • imaginaryPole (j.1 + 1)) z
    exact ((harmonicAt_realPole (j.1 + 1) hz).const_smul).add
      ((harmonicAt_imaginaryPole (j.1 + 1) hz).const_smul)
  have hsum : HarmonicAt (fun w ↦ ∑ j : Fin N, mode j w) z :=
    harmonicAt_finset_sum Finset.univ mode (fun j _ ↦ hmode j)
  have hlog : HarmonicAt
      (c 0 • PuncturePrincipalParts.logarithmic) z :=
    (PuncturePrincipalParts.harmonicAt_logarithmic hz).const_smul
  change HarmonicAt
    (c 0 • PuncturePrincipalParts.logarithmic +
      fun w ↦ ∑ j : Fin N, mode j w) z
  exact hlog.add hsum

/-- The arbitrary-order family is linear in its coefficients. -/
theorem principalPart_add (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) :
    principalPart N (c + d) = principalPart N c + principalPart N d := by
  funext z
  simp only [principalPart, Pi.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

theorem principalPart_smul (N : ℕ) (a : ℝ) (c : Fin (2 * N + 1) → ℝ) :
    principalPart N (a • c) = a • principalPart N c := by
  funext z
  simp [principalPart, Finset.mul_sum, mul_add, mul_assoc]

theorem principalPart_sub (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) :
    principalPart N (c - d) = principalPart N c - principalPart N d := by
  rw [sub_eq_add_neg, principalPart_add]
  have hneg := principalPart_smul N (-1) d
  simp only [neg_one_smul] at hneg
  rw [hneg, sub_eq_add_neg]

/-- Exact cylinder reading of the full arbitrary-order principal part.  This
is the finite exponential polynomial used to recover the coefficients from
boundedness at the puncture. -/
theorem principalPart_punctureExp
    (N : ℕ) (c : Fin (2 * N + 1) → ℝ) (t θ : ℝ) :
    principalPart N c
        (HuberOssermanBridge.punctureExp
          (PuncturePrincipalParts.cylinderPoint t θ)) =
      c 0 * t +
        ∑ j : Fin N,
          (c (realIndex j) *
              (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
                Real.cos (((j : ℕ) + 1 : ℝ) * θ)) +
            c (imaginaryIndex j) *
              (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
                Real.sin (((j : ℕ) + 1 : ℝ) * θ))) := by
  rw [principalPart, PuncturePrincipalParts.logarithmic_punctureExp]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [realPole_punctureExp, imaginaryPole_punctureExp]
  norm_cast

/-- On the positive cylinder ray all sine modes vanish. -/
theorem principalPart_punctureExp_zero
    (N : ℕ) (c : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    principalPart N c
        (HuberOssermanBridge.punctureExp
          (PuncturePrincipalParts.cylinderPoint t 0)) =
      c 0 * t +
        ∑ j : Fin N,
          c (realIndex j) * Real.exp (((j : ℕ) + 1 : ℝ) * t) := by
  rw [principalPart_punctureExp]
  simp

/-- At order one the new definition is exactly the pre-existing three-mode
family, not merely an isomorphic copy. -/
theorem principalPart_one_eq (c : Fin 3 → ℝ) :
    principalPart 1 c = PuncturePrincipalParts.principalPart c := by
  funext z
  simp [principalPart, realIndex, imaginaryIndex, realPole, imaginaryPole,
    complexPole, PuncturePrincipalParts.principalPart,
    PuncturePrincipalParts.realPole, PuncturePrincipalParts.imaginaryPole]
  ring

end SteklovLean.HigherOrderPuncturePrincipalParts

section AxiomCheck

open SteklovLean.HigherOrderPuncturePrincipalParts

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.harmonicAt_principalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonicAt_principalPart

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.contDiffAt_principalPart_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_principalPart_top

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.complexPole_punctureExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complexPole_punctureExp

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.principalPart_punctureExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_punctureExp

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.principalPart_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_sub

/-- info: 'SteklovLean.HigherOrderPuncturePrincipalParts.principalPart_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_one_eq

end AxiomCheck
