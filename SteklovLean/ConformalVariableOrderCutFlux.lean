module

public import SteklovLean.CatenoidCutFluxRepIndependence
public import SteklovLean.ConcreteSeamFourierPairing
public import SteklovLean.HigherOrderPuncturePrincipalParts
public import SteklovLean.ConformalArticleAsymptoticExtraction

@[expose] public section

/-!
# The physical cut flux of a variable-order conformal Fourier head

This file computes the literal angular cut integral for the finite Laurent--Taylor head at one
puncture.  Its zero mode is `d₀ + c₀ t`; its frequency `j + 1` modes have growing coefficient `c`
and decaying coefficient `d/(j+1)`.  The division is the normalization forced by

`d_(2j-1) + i d_(2j) = 2 / (j-1)! * partial_zeta^j v(0)`.

With this normalization the physical Wronskian of every cosine or sine mode is exactly
`2 (c D - d C)`.  Angular integration supplies `π`, while the affine zero mode supplies `2π`.
Consequently the full cut flux is the explicit symplectic form of the conformal paper, for every
finite order.  The result here is local to one puncture; the global Green identity still has to
identify the flux of an arbitrary physical harmonic representative with this finite head.
-/

open Real intervalIntegral MeasureTheory
open scoped Real Manifold ContDiff

noncomputable section

namespace SteklovLean.ConformalVariableOrderCutFlux

open SteklovLean.CatenoidCutFlux
open SteklovLean.CatenoidCutFluxRepIndependence
open SteklovLean.ConcreteSeamFourierPairing
open SteklovLean.HigherOrderPuncturePrincipalParts
open SteklovLean.ConformalVariableOrderAsymptoticData
open SteklovLean.ConformalArticleAsymptoticExtraction

/-! ## Integer-frequency angular integrals -/

/-- Every nonzero integer cosine has square integral `π` over a full period. -/
theorem integral_cos_sq_intMul {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) ^ 2) = Real.pi := by
  have h2k : 2 * k ≠ 0 := by omega
  have hzero := integral_cos_intMul (k := 2 * k) h2k
  have hfun : (fun θ : ℝ => Real.cos ((k : ℝ) * θ) ^ 2) =
      fun θ => (1 + Real.cos (((2 * k : ℤ) : ℝ) * θ)) / 2 := by
    funext θ
    have h := Real.cos_two_mul ((k : ℝ) * θ)
    have harg : (((2 * k : ℤ) : ℝ) * θ) = 2 * ((k : ℝ) * θ) := by
      push_cast
      ring
    rw [harg, h]
    ring
  rw [hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, hzero]
  ring

/-- Every nonzero integer sine has square integral `π` over a full period. -/
theorem integral_sin_sq_intMul {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) ^ 2) = Real.pi := by
  have h2k : 2 * k ≠ 0 := by omega
  have hzero := integral_cos_intMul (k := 2 * k) h2k
  have hfun : (fun θ : ℝ => Real.sin ((k : ℝ) * θ) ^ 2) =
      fun θ => (1 - Real.cos (((2 * k : ℤ) : ℝ) * θ)) / 2 := by
    funext θ
    have h := Real.cos_two_mul ((k : ℝ) * θ)
    have hs := Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
    have harg : (((2 * k : ℤ) : ℝ) * θ) = 2 * ((k : ℝ) * θ) := by
      push_cast
      ring
    rw [harg, h]
    linarith
  rw [hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, hzero]
  ring

/-- Sine and cosine of the same nonzero integer frequency are orthogonal. -/
theorem integral_cos_sin_intMul {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) = 0 := by
  have h2k : 2 * k ≠ 0 := by omega
  have hzero := integral_sin_intMul (k := 2 * k) h2k
  have hfun : (fun θ : ℝ =>
      Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ => Real.sin (((2 * k : ℤ) : ℝ) * θ) / 2 := by
    funext θ
    have h := Real.sin_two_mul ((k : ℝ) * θ)
    have harg : (((2 * k : ℤ) : ℝ) * θ) = 2 * ((k : ℝ) * θ) := by
      push_cast
      ring
    rw [harg, h]
    ring
  rw [hfun, intervalIntegral.integral_div, hzero]
  ring

/-! ## One angular block -/

/-- A real cosine--sine block of positive integer frequency `j+1`. -/
def angularMode (j : ℕ) (a b θ : ℝ) : ℝ :=
  a * Real.cos (((j : ℝ) + 1) * θ) + b * Real.sin (((j : ℝ) + 1) * θ)

@[fun_prop] theorem continuous_angularMode (j : ℕ) (a b : ℝ) :
    Continuous (angularMode j a b) := by
  unfold angularMode
  fun_prop

/-- The full-period pairing of two blocks of the same frequency. -/
theorem integral_angularMode_mul_same (j : ℕ) (a b A B : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      angularMode j a b θ * angularMode j A B θ) = Real.pi * (a * A + b * B) := by
  let k : ℤ := (j : ℤ) + 1
  have hk : k ≠ 0 := by omega
  have hcos := integral_cos_sq_intMul (k := k) hk
  have hsin := integral_sin_sq_intMul (k := k) hk
  have hcs := integral_cos_sin_intMul (k := k) hk
  have hsc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) = 0 := by
    rw [show (fun θ : ℝ => Real.sin ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ => Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ) from by
        funext θ
        ring]
    exact hcs
  have hkcast : (k : ℝ) = (j : ℝ) + 1 := by
    simp [k]
  simp only [angularMode, ← hkcast]
  rw [show (fun θ => (a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ)) *
        (A * Real.cos ((k : ℝ) * θ) + B * Real.sin ((k : ℝ) * θ))) =
      (fun θ => (a * A) * Real.cos ((k : ℝ) * θ) ^ 2 +
        ((a * B) * (Real.cos ((k : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
        ((b * A) * (Real.sin ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
        (b * B) * Real.sin ((k : ℝ) * θ) ^ 2))) from by funext θ; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos, hcs, hsc, hsin]
  ring

/-- Blocks of two distinct positive integer frequencies are orthogonal. -/
theorem integral_angularMode_mul_of_ne {j k : ℕ} (hjk : j ≠ k) (a b A B : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      angularMode j a b θ * angularMode k A B θ) = 0 := by
  let m : ℤ := (j : ℤ) + 1
  let n : ℤ := (k : ℤ) + 1
  have hmn : m ≠ n := by
    intro h
    apply hjk
    have hcast : (j : ℤ) = (k : ℤ) := by
      dsimp [m, n] at h
      omega
    exact_mod_cast hcast
  have hm : m - n ≠ 0 := sub_ne_zero.mpr hmn
  have hp : m + n ≠ 0 := by
    dsimp [m, n]
    omega
  have icc := integral_cosk_cosl (k := m) (l := n) hm hp
  have iss := integral_sink_sinl (k := m) (l := n) hm hp
  have ics := integral_cosk_sinl (k := m) (l := n) hm hp
  have isc := integral_sink_cosl (k := m) (l := n) hm hp
  have hmcast : (m : ℝ) = (j : ℝ) + 1 := by simp [m]
  have hncast : (n : ℝ) = (k : ℝ) + 1 := by simp [n]
  simp only [angularMode, ← hmcast, ← hncast]
  rw [show (fun θ => (a * Real.cos ((m : ℝ) * θ) + b * Real.sin ((m : ℝ) * θ)) *
        (A * Real.cos ((n : ℝ) * θ) + B * Real.sin ((n : ℝ) * θ))) =
      (fun θ => (a * A) * (Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) +
        ((a * B) * (Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) +
        ((b * A) * (Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) +
        (b * B) * (Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)))))
      from by funext θ; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    icc, ics, isc, iss]
  ring

/-- A positive-frequency block has zero average. -/
theorem integral_angularMode (j : ℕ) (a b : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularMode j a b θ) = 0 := by
  let k : ℤ := (j : ℤ) + 1
  have hk : k ≠ 0 := by omega
  have hc := integral_cos_intMul (k := k) hk
  have hs := integral_sin_intMul (k := k) hk
  have hkcast : (k : ℝ) = (j : ℝ) + 1 := by simp [k]
  simp only [angularMode, ← hkcast]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, hs]
  ring

/-! ## Finite Fourier polynomials -/

/-- A real finite Fourier polynomial with frequencies `1, ..., N`. -/
def fourierPolynomial (N : ℕ) (a0 : ℝ) (a b : Fin N → ℝ) (θ : ℝ) : ℝ :=
  a0 + ∑ j : Fin N, angularMode j.1 (a j) (b j) θ

@[fun_prop] theorem continuous_fourierPolynomial (N : ℕ) (a0 : ℝ)
    (a b : Fin N → ℝ) : Continuous (fourierPolynomial N a0 a b) := by
  unfold fourierPolynomial
  fun_prop

theorem integral_sum_angularMode (N : ℕ) (a b : Fin N → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ j : Fin N, angularMode j.1 (a j) (b j) θ) = 0 := by
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_angularMode j.1 (a j) (b j)).intervalIntegrable _ _)]
  simp_rw [integral_angularMode]
  simp

theorem integral_angularMode_mul_sum {N : ℕ} (j : Fin N)
    (a b : ℝ) (A B : Fin N → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularMode j.1 a b θ *
      (∑ k : Fin N, angularMode k.1 (A k) (B k) θ)) =
      Real.pi * (a * A j + b * B j) := by
  rw [show (fun θ => angularMode j.1 a b θ *
        (∑ k : Fin N, angularMode k.1 (A k) (B k) θ)) =
      fun θ => ∑ k : Fin N,
        angularMode j.1 a b θ * angularMode k.1 (A k) (B k) θ from by
      funext θ
      rw [Finset.mul_sum]]
  have hsum : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ k : Fin N, angularMode j.1 a b θ * angularMode k.1 (A k) (B k) θ) =
      ∑ k : Fin N, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularMode j.1 a b θ * angularMode k.1 (A k) (B k) θ) := by
    simpa only [Finset.sum_apply] using
      (intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun k θ => angularMode j.1 a b θ * angularMode k.1 (A k) (B k) θ)
        (fun k _ => ((continuous_angularMode j.1 a b).mul
          (continuous_angularMode k.1 (A k) (B k))).intervalIntegrable _ _))
  rw [hsum]
  rw [Finset.sum_eq_single j]
  · exact integral_angularMode_mul_same j.1 a b (A j) (B j)
  · intro k _ hkj
    apply integral_angularMode_mul_of_ne
    intro hjk
    apply hkj
    exact Fin.ext hjk.symm
  · simp

theorem integral_sum_angularMode_mul_sum (N : ℕ)
    (a b A B : Fin N → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ j : Fin N, angularMode j.1 (a j) (b j) θ) *
        (∑ k : Fin N, angularMode k.1 (A k) (B k) θ)) =
      Real.pi * ∑ j : Fin N, (a j * A j + b j * B j) := by
  rw [show (fun θ =>
        (∑ j : Fin N, angularMode j.1 (a j) (b j) θ) *
          (∑ k : Fin N, angularMode k.1 (A k) (B k) θ)) =
      fun θ => ∑ j : Fin N, angularMode j.1 (a j) (b j) θ *
        (∑ k : Fin N, angularMode k.1 (A k) (B k) θ) from by
      funext θ
      rw [Finset.sum_mul]]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable
    exact (continuous_angularMode j.1 (a j) (b j)).mul
      (continuous_finsetSum _ fun k _ => continuous_angularMode k.1 (A k) (B k))) ]
  simp_rw [integral_angularMode_mul_sum]
  rw [← Finset.mul_sum]

/-- Parseval pairing for finite real Fourier polynomials, with the exact full-period constants. -/
theorem integral_fourierPolynomial_mul (N : ℕ)
    (a0 A0 : ℝ) (a b A B : Fin N → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourierPolynomial N a0 a b θ * fourierPolynomial N A0 A B θ) =
      2 * Real.pi * (a0 * A0) +
        Real.pi * ∑ j : Fin N, (a j * A j + b j * B j) := by
  unfold fourierPolynomial
  rw [show (fun θ =>
        (a0 + ∑ j : Fin N, angularMode j.1 (a j) (b j) θ) *
          (A0 + ∑ k : Fin N, angularMode k.1 (A k) (B k) θ)) =
      fun θ => a0 * A0 +
        a0 * (∑ k : Fin N, angularMode k.1 (A k) (B k) θ) +
        (∑ j : Fin N, angularMode j.1 (a j) (b j) θ) * A0 +
        (∑ j : Fin N, angularMode j.1 (a j) (b j) θ) *
          (∑ k : Fin N, angularMode k.1 (A k) (B k) θ) from by
      funext θ
      ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,
    integral_sum_angularMode, integral_sum_angularMode,
    integral_sum_angularMode_mul_sum]
  ring

/-! ## The normalized radial Wronskian -/

/-- For the paper normalization `beta = d/m`, the axial Wronskian loses every frequency factor. -/
theorem normalized_radial_wronskian (m c d C D t : ℝ) (hm : m ≠ 0) :
    radialF m C (D / m) t * radialFD m c (d / m) t -
        radialF m c (d / m) t * radialFD m C (D / m) t =
      2 * (c * D - d * C) := by
  simp only [radialF, radialFD]
  have he : Real.exp (m * t) * Real.exp (-(m * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  field_simp
  ring_nf
  calc
    _ = (Real.exp (m * t) * Real.exp (-(m * t))) *
        (-(C * m * d * 2) + m * D * c * 2) := by ring
    _ = _ := by rw [he]; ring

/-! ## The physical finite head -/

/-- The positive real frequency attached to the zero-based index `j`. -/
def frequency (j : ℕ) : ℝ := (j : ℝ) + 1

theorem frequency_ne_zero (j : ℕ) : frequency j ≠ 0 := by
  unfold frequency
  positivity

/-- The radial cosine coefficient of the finite conformal head. -/
def radialReal {N : ℕ} (c d : Fin (2 * N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  radialF (frequency j.1) (c (realIndex j)) (d (realIndex j) / frequency j.1) t

/-- The radial sine coefficient of the finite conformal head. -/
def radialImaginary {N : ℕ} (c d : Fin (2 * N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  radialF (frequency j.1) (c (imaginaryIndex j))
    (d (imaginaryIndex j) / frequency j.1) t

/-- Longitudinal derivative of the radial cosine coefficient. -/
def radialRealD {N : ℕ} (c d : Fin (2 * N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  radialFD (frequency j.1) (c (realIndex j)) (d (realIndex j) / frequency j.1) t

/-- Longitudinal derivative of the radial sine coefficient. -/
def radialImaginaryD {N : ℕ} (c d : Fin (2 * N + 1) → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  radialFD (frequency j.1) (c (imaginaryIndex j))
    (d (imaginaryIndex j) / frequency j.1) t

/-- The literal finite Laurent--Taylor head in the cylindrical variables `(t,θ)`. -/
def conformalHead (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) : ℝ → ℝ → ℝ :=
  fun t θ => fourierPolynomial N (d 0 + c 0 * t)
    (radialReal c d t) (radialImaginary c d t) θ

/-- Its explicit longitudinal derivative. -/
def conformalHeadD (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) : ℝ → ℝ → ℝ :=
  fun t θ => fourierPolynomial N (c 0)
    (radialRealD c d t) (radialImaginaryD c d t) θ

/-- The Taylor polynomial encoded by the paper's regular coefficients.  The coefficient of
`exp(-(j+1)t)` is `d/(j+1)`, exactly as forced by the derivative normalization used to define `d`. -/
def regularTaylorHead (N : ℕ) (d : Fin (2 * N + 1) → ℝ) : ℝ → ℝ → ℝ :=
  fun t θ => d 0 + ∑ j : Fin N,
    ((d (realIndex j) / frequency j.1) * Real.exp (-(frequency j.1) * t) *
        Real.cos (frequency j.1 * θ) +
      (d (imaginaryIndex j) / frequency j.1) * Real.exp (-(frequency j.1) * t) *
        Real.sin (frequency j.1 * θ))

/-- The finite cylinder head is literally the Laurent principal part plus its normalized Taylor
head, evaluated in `z = exp(-(t+iθ))`. -/
theorem conformalHead_eq_principalPart_add_regularTaylorHead
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) (t θ : ℝ) :
    conformalHead N c d t θ =
      principalPart N c
          (HuberOssermanBridge.punctureExp
            (PuncturePrincipalParts.cylinderPoint t θ)) +
        regularTaylorHead N d t θ := by
  rw [principalPart_punctureExp]
  unfold conformalHead fourierPolynomial regularTaylorHead
  have hmode : ∀ j : Fin N,
      angularMode j.1 (radialReal c d t j) (radialImaginary c d t j) θ =
        (c (realIndex j) *
            (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
              Real.cos (((j : ℕ) + 1 : ℝ) * θ)) +
          c (imaginaryIndex j) *
            (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
              Real.sin (((j : ℕ) + 1 : ℝ) * θ))) +
        ((d (realIndex j) / frequency j.1) * Real.exp (-(frequency j.1) * t) *
            Real.cos (frequency j.1 * θ) +
          (d (imaginaryIndex j) / frequency j.1) * Real.exp (-(frequency j.1) * t) *
            Real.sin (frequency j.1 * θ)) := by
    intro j
    simp only [angularMode, radialReal, radialImaginary, radialF, frequency]
    norm_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hmode j), Finset.sum_add_distrib]
  ring

theorem hasDerivAt_radialReal {N : ℕ} (c d : Fin (2 * N + 1) → ℝ)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s => radialReal c d s j) (radialRealD c d t j) t :=
  hasDerivAt_radialF _ _ _ _

theorem hasDerivAt_radialImaginary {N : ℕ} (c d : Fin (2 * N + 1) → ℝ)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s => radialImaginary c d s j) (radialImaginaryD c d t j) t :=
  hasDerivAt_radialF _ _ _ _

/-- The displayed `conformalHeadD` is the actual derivative of the physical head. -/
theorem hasDerivAt_conformalHead (N : ℕ) (c d : Fin (2 * N + 1) → ℝ)
    (t θ : ℝ) :
    HasDerivAt (fun s => conformalHead N c d s θ) (conformalHeadD N c d t θ) t := by
  have h0 : HasDerivAt (fun s : ℝ => d 0 + c 0 * s) (c 0) t := by
    exact hasDerivAt_affine (d 0) (c 0) t
  have hm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt
        (fun s => angularMode j.1 (radialReal c d s j) (radialImaginary c d s j) θ)
        (angularMode j.1 (radialRealD c d t j) (radialImaginaryD c d t j) θ) t := by
    intro j _
    unfold angularMode
    exact ((hasDerivAt_radialReal c d t j).mul_const _).add
      ((hasDerivAt_radialImaginary c d t j).mul_const _)
  have hsum := HasDerivAt.fun_sum hm
  change HasDerivAt
    ((fun s : ℝ => d 0 + c 0 * s) +
      fun s => ∑ j : Fin N,
        angularMode j.1 (radialReal c d s j) (radialImaginary c d s j) θ)
    (c 0 + ∑ j : Fin N,
      angularMode j.1 (radialRealD c d t j) (radialImaginaryD c d t j) θ) t
  exact h0.add hsum

theorem deriv_conformalHead (N : ℕ) (c d : Fin (2 * N + 1) → ℝ)
    (t θ : ℝ) :
    deriv (fun s => conformalHead N c d s θ) t = conformalHeadD N c d t θ :=
  (hasDerivAt_conformalHead N c d t θ).deriv

/-- The coefficient pairing written in the paper's zero/cosine/sine block order. -/
def blockPairing (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) : ℝ :=
  c 0 * d 0 + ∑ j : Fin N,
    (c (realIndex j) * d (realIndex j) +
      c (imaginaryIndex j) * d (imaginaryIndex j))

/-- The exact enumeration behind the paper's block order: zero, then the cosine/sine pair of each
positive frequency. -/
def coefficientIndexEquiv (N : ℕ) :
    (Fin 1 ⊕ (Fin N × Fin 2)) ≃ Fin (2 * N + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

@[simp] theorem coefficientIndexEquiv_zero (N : ℕ) :
    coefficientIndexEquiv N (Sum.inl 0) = 0 := by
  rfl

@[simp] theorem coefficientIndexEquiv_real {N : ℕ} (j : Fin N) :
    coefficientIndexEquiv N (Sum.inr (j, 0)) = realIndex j := by
  apply Fin.ext
  simp [coefficientIndexEquiv, realIndex, finProdFinEquiv, finSumFinEquiv]
  omega

@[simp] theorem coefficientIndexEquiv_imaginary {N : ℕ} (j : Fin N) :
    coefficientIndexEquiv N (Sum.inr (j, 1)) = imaginaryIndex j := by
  apply Fin.ext
  simp [coefficientIndexEquiv, imaginaryIndex, finProdFinEquiv, finSumFinEquiv]
  omega

/-- The block pairing is literally `Matrix.dotProduct` in the canonical `Fin (2N+1)` order. -/
theorem blockPairing_eq_dotProduct (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) :
    blockPairing N c d = dotProduct c d := by
  unfold blockPairing dotProduct
  rw [← Equiv.sum_comp (coefficientIndexEquiv N) (fun i => c i * d i)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- The actual angular cut flux of two finite heads. -/
def headCutFlux (N : ℕ) (c d C D : Fin (2 * N + 1) → ℝ) (t : ℝ) : ℝ :=
  catenoidCutFlux (conformalHead N c d) (conformalHead N C D) t

/-- **Exact physical cut-flux formula at one puncture and arbitrary order.** -/
theorem headCutFlux_eq (N : ℕ) (c d C D : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    headCutFlux N c d C D t =
      2 * Real.pi * (blockPairing N c D - blockPairing N d C) := by
  rw [headCutFlux, catenoidCutFlux]
  simp only [deriv_conformalHead]
  have hi1 : IntervalIntegrable
      (fun θ => conformalHead N C D t θ * conformalHeadD N c d t θ)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact (continuous_fourierPolynomial N _ _ _).mul
      (continuous_fourierPolynomial N _ _ _)
  have hi2 : IntervalIntegrable
      (fun θ => conformalHead N c d t θ * conformalHeadD N C D t θ)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact (continuous_fourierPolynomial N _ _ _).mul
      (continuous_fourierPolynomial N _ _ _)
  rw [intervalIntegral.integral_sub hi1 hi2]
  simp only [conformalHead, conformalHeadD]
  rw [integral_fourierPolynomial_mul, integral_fourierPolynomial_mul]
  have hreal : ∀ j : Fin N,
      radialReal C D t j * radialRealD c d t j -
          radialReal c d t j * radialRealD C D t j =
        2 * (c (realIndex j) * D (realIndex j) -
          d (realIndex j) * C (realIndex j)) := by
    intro j
    exact normalized_radial_wronskian _ _ _ _ _ _ (frequency_ne_zero j.1)
  have himag : ∀ j : Fin N,
      radialImaginary C D t j * radialImaginaryD c d t j -
          radialImaginary c d t j * radialImaginaryD C D t j =
        2 * (c (imaginaryIndex j) * D (imaginaryIndex j) -
          d (imaginaryIndex j) * C (imaginaryIndex j)) := by
    intro j
    exact normalized_radial_wronskian _ _ _ _ _ _ (frequency_ne_zero j.1)
  simp only [blockPairing]
  have hmode :
      (∑ j : Fin N,
          (radialReal C D t j * radialRealD c d t j +
            radialImaginary C D t j * radialImaginaryD c d t j)) -
        ∑ j : Fin N,
          (radialReal c d t j * radialRealD C D t j +
            radialImaginary c d t j * radialImaginaryD C D t j) =
      2 * ∑ j : Fin N,
        ((c (realIndex j) * D (realIndex j) +
            c (imaginaryIndex j) * D (imaginaryIndex j)) -
          (d (realIndex j) * C (realIndex j) +
            d (imaginaryIndex j) * C (imaginaryIndex j))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination hreal j + himag j
  rw [Finset.sum_sub_distrib] at hmode
  linear_combination Real.pi * hmode

/-- The same physical formula in the canonical dot-product coordinates used by `omega`. -/
theorem headCutFlux_eq_dotProduct
    (N : ℕ) (c d C D : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    headCutFlux N c d C D t =
      2 * Real.pi * (dotProduct c D - dotProduct d C) := by
  rw [headCutFlux_eq, blockPairing_eq_dotProduct, blockPairing_eq_dotProduct]

/-- Sum of the literal cut integrals over every end, with an independent cut height on each end. -/
def totalHeadCutFlux (J : Type*) [Fintype J] (order : J → ℕ)
    (u v : Data J order) (t : J → ℝ) : ℝ :=
  ∑ l, headCutFlux (order l) (u.1 l) (u.2 l) (v.1 l) (v.2 l) (t l)

/-- **The physical finite-head cut flux over all ends is exactly the paper's `omega`.**

This theorem simultaneously covers every finite end set and every varying order `N_l`.  The cut
heights disappear because each mode Wronskian is constant. -/
theorem totalHeadCutFlux_eq_omega (J : Type*) [Fintype J] (order : J → ℕ)
    (u v : Data J order) (t : J → ℝ) :
    totalHeadCutFlux J order u v t = omega J order u v := by
  simp only [totalHeadCutFlux, headCutFlux_eq_dotProduct, omega_apply, pairing]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Changing any finite collection of cut heights does not change the finite-head flux. -/
theorem totalHeadCutFlux_independent (J : Type*) [Fintype J] (order : J → ℕ)
    (u v : Data J order) (s t : J → ℝ) :
    totalHeadCutFlux J order u v s = totalHeadCutFlux J order u v t := by
  rw [totalHeadCutFlux_eq_omega, totalHeadCutFlux_eq_omega]

/-- Specialization to the literal physical asymptotic-data map `q` of the article. -/
theorem totalHeadCutFlux_asymptoticDataMap_eq_omega
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype J] (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (t : J → ℝ) :
    totalHeadCutFlux J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) t =
      omega J order (asymptoticDataMap order G u) (asymptoticDataMap order G v) :=
  totalHeadCutFlux_eq_omega J order _ _ t

end SteklovLean.ConformalVariableOrderCutFlux

section AxiomCheck

open SteklovLean.ConformalVariableOrderCutFlux

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.integral_cos_sq_intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_cos_sq_intMul

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.integral_angularMode_mul_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_angularMode_mul_same

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.integral_angularMode_mul_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_angularMode_mul_of_ne

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.normalized_radial_wronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_radial_wronskian

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.hasDerivAt_conformalHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_conformalHead

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.conformalHead_eq_principalPart_add_regularTaylorHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalHead_eq_principalPart_add_regularTaylorHead

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.blockPairing_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockPairing_eq_dotProduct

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.headCutFlux_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headCutFlux_eq_dotProduct

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.totalHeadCutFlux_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalHeadCutFlux_eq_omega

/-- info: 'SteklovLean.ConformalVariableOrderCutFlux.totalHeadCutFlux_asymptoticDataMap_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalHeadCutFlux_asymptoticDataMap_eq_omega

end AxiomCheck
