module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Local Weierstrass differential data from harmonic conformal coordinates

The carrier is an explicit open subset of the complex plane. Coordinate
harmonicity and conformality are inputs, not meromorphic data or a desired
representation. No extension at a puncture or geometric chart is inferred.
-/
noncomputable section
set_option autoImplicit false
open Set InnerProductSpace
namespace SteklovLean.LocalWeierstrassData

/-- Twice the Wirtinger derivative of a real coordinate function. -/
def coordinateForm (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ)

theorem differentiableAt_coordinateForm {u : ℂ → ℝ} {z : ℂ}
    (hu : HarmonicAt u z) : DifferentiableAt ℂ (coordinateForm u) z :=
  HarmonicAt.differentiableAt_complex_partial hu

/-- The isotropy equation is derived from the two actual coordinate
conformality equations for the x and y directional derivatives. -/
theorem coordinateForm_null (u : Fin 3 → ℂ → ℝ) (z : ℂ)
    (hequal : (fderiv ℝ (u 0) z 1)^2 + (fderiv ℝ (u 1) z 1)^2 +
      (fderiv ℝ (u 2) z 1)^2 =
      (fderiv ℝ (u 0) z Complex.I)^2 + (fderiv ℝ (u 1) z Complex.I)^2 +
      (fderiv ℝ (u 2) z Complex.I)^2)
    (hortho : fderiv ℝ (u 0) z 1 * fderiv ℝ (u 0) z Complex.I +
      fderiv ℝ (u 1) z 1 * fderiv ℝ (u 1) z Complex.I +
      fderiv ℝ (u 2) z 1 * fderiv ℝ (u 2) z Complex.I = 0) :
    coordinateForm (u 0) z ^ 2 + coordinateForm (u 1) z ^ 2 +
      coordinateForm (u 2) z ^ 2 = 0 := by
  apply Complex.ext <;>
    simp [coordinateForm, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

/-- The standard Weierstrass function, computed from the actual coordinate forms. -/
def weierstrassF (u : Fin 3 → ℂ → ℝ) (z : ℂ) : ℂ :=
  coordinateForm (u 0) z - Complex.I * coordinateForm (u 1) z

/-- Stereographic quotient on the patch where the denominator is nonzero. -/
def weierstrassG (u : Fin 3 → ℂ → ℝ) (z : ℂ) : ℂ :=
  coordinateForm (u 2) z / weierstrassF u z

/-- Algebraic reconstruction from an isotropic vector, with its denominator
condition stated explicitly. No representation conclusion is an input. -/
theorem null_reconstruction (p q t : ℂ) (hn : p^2 + q^2 + t^2 = 0)
    (hf : p - Complex.I*q ≠ 0) :
    p = (p-Complex.I*q) * (1-(t/(p-Complex.I*q))^2) / 2 ∧
    q = Complex.I*(p-Complex.I*q) * (1+(t/(p-Complex.I*q))^2) / 2 ∧
    t = (p-Complex.I*q)*(t/(p-Complex.I*q)) := by
  have hprod : (p-Complex.I*q)*(p+Complex.I*q) = -t^2 := by
    calc
      _ = p^2 + q^2 := by ring_nf; simp [Complex.I_sq]
      _ = -t^2 := by linear_combination hn
  have hB : p+Complex.I*q = -(p-Complex.I*q)*(t/(p-Complex.I*q))^2 := by
    apply (mul_left_cancel₀ hf)
    rw [hprod]
    field_simp [hf]
  constructor
  · linear_combination (1/2 : ℂ) * hB
  constructor
  · have hq : 2*Complex.I*q = -((p-Complex.I*q)*(1+(t/(p-Complex.I*q))^2)) := by
      linear_combination hB
    calc
      q = -Complex.I*(2*Complex.I*q)/2 := by ring_nf; simp [Complex.I_sq]
      _ = _ := by rw [hq]; ring
  · field_simp

/-- Harmonic coordinates produce holomorphic differential coefficients on
any supplied open coordinate domain, including a punctured disk. -/
theorem analyticOnNhd_coordinateForm {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u U) :
    AnalyticOnNhd ℂ (coordinateForm u) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  exact (differentiableAt_coordinateForm (hu z hz)).differentiableWithinAt

/-- The computed Weierstrass function is holomorphic throughout the domain. -/
theorem analyticOnNhd_weierstrassF {U : Set ℂ} (hU : IsOpen U)
    {u : Fin 3 → ℂ → ℝ} (hu : ∀ i, HarmonicOnNhd (u i) U) :
    AnalyticOnNhd ℂ (weierstrassF u) U := by
  intro z hz
  exact (analyticOnNhd_coordinateForm hU (hu 0) z hz).sub
    (analyticAt_const.mul (analyticOnNhd_coordinateForm hU (hu 1) z hz))

/-- Its stereographic quotient is holomorphic at every point of the
nonvanishing denominator patch. This is not an extension at a missing puncture. -/
theorem differentiableAt_weierstrassG {u : Fin 3 → ℂ → ℝ} {z : ℂ}
    (hu : ∀ i, HarmonicAt (u i) z) (hf : weierstrassF u z ≠ 0) :
    DifferentiableAt ℂ (weierstrassG u) z := by
  exact (differentiableAt_coordinateForm (hu 2)).div
    ((differentiableAt_coordinateForm (hu 0)).sub
      ((differentiableAt_const Complex.I).mul (differentiableAt_coordinateForm (hu 1)))) hf

/-- The quotient is meromorphic at every *included* coordinate point,
including zeros of its holomorphic denominator. No behavior at an omitted
puncture follows from this statement. -/
theorem meromorphicAt_weierstrassG {U : Set ℂ} (hU : IsOpen U)
    {u : Fin 3 → ℂ → ℝ} (hu : ∀ i, HarmonicOnNhd (u i) U)
    {z : ℂ} (hz : z ∈ U) : MeromorphicAt (weierstrassG u) z := by
  exact (analyticOnNhd_coordinateForm hU (hu 2) z hz).meromorphicAt.div
    (analyticOnNhd_weierstrassF hU hu z hz).meromorphicAt

/-- The three original differential coefficients are reconstructed from the
data computed above, using only the actual conformality equations. -/
theorem coordinateForm_reconstruction (u : Fin 3 → ℂ → ℝ) (z : ℂ)
    (hequal : (fderiv ℝ (u 0) z 1)^2 + (fderiv ℝ (u 1) z 1)^2 +
      (fderiv ℝ (u 2) z 1)^2 =
      (fderiv ℝ (u 0) z Complex.I)^2 + (fderiv ℝ (u 1) z Complex.I)^2 +
      (fderiv ℝ (u 2) z Complex.I)^2)
    (hortho : fderiv ℝ (u 0) z 1 * fderiv ℝ (u 0) z Complex.I +
      fderiv ℝ (u 1) z 1 * fderiv ℝ (u 1) z Complex.I +
      fderiv ℝ (u 2) z 1 * fderiv ℝ (u 2) z Complex.I = 0)
    (hf : weierstrassF u z ≠ 0) :
    coordinateForm (u 0) z = weierstrassF u z * (1 - weierstrassG u z ^ 2) / 2 ∧
    coordinateForm (u 1) z = Complex.I * weierstrassF u z * (1 + weierstrassG u z ^ 2) / 2 ∧
    coordinateForm (u 2) z = weierstrassF u z * weierstrassG u z :=
  null_reconstruction _ _ _ (coordinateForm_null u z hequal hortho) hf

/-- The real part of the constructed differential is the *actual* real
coordinate differential in every direction, fixing the sign and factor. -/
theorem coordinateForm_real_differential (u : ℂ → ℝ) (z v : ℂ) :
    (coordinateForm u z * v).re = fderiv ℝ u z v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hd := (fderiv ℝ u z).map_add (v.re • (1 : ℂ)) (v.im • Complex.I)
  rw [← hv, map_smul, map_smul] at hd
  simp only [smul_eq_mul] at hd
  simp [coordinateForm, Complex.mul_re, Complex.mul_im]
  nlinarith [hd]

/-- A nonzero isotropic differential always has a nonzero stereographic
denominator in one of the two reflected ambient frames. -/
theorem nonzero_null_has_patch (p q t : ℂ) (hn : p^2 + q^2 + t^2 = 0)
    (hzero : ¬ (p = 0 ∧ q = 0 ∧ t = 0)) :
    p - Complex.I*q ≠ 0 ∨ p + Complex.I*q ≠ 0 := by
  by_contra h
  push Not at h
  have hp : p = 0 := by linear_combination (1/2 : ℂ) * h.1 + (1/2 : ℂ) * h.2
  have hIq : Complex.I*q = 0 := by linear_combination (1/2 : ℂ) * h.2 - (1/2 : ℂ) * h.1
  have hq : q = 0 := (mul_eq_zero.mp hIq).resolve_left Complex.I_ne_zero
  have ht2 : t^2 = 0 := by simpa [hp, hq] using hn
  have ht : t = 0 := (sq_eq_zero_iff.mp ht2)
  exact hzero ⟨hp, hq, ht⟩

end SteklovLean.LocalWeierstrassData

/-- info: 'SteklovLean.LocalWeierstrassData.differentiableAt_coordinateForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.differentiableAt_coordinateForm

/-- info: 'SteklovLean.LocalWeierstrassData.coordinateForm_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.coordinateForm_null

/-- info: 'SteklovLean.LocalWeierstrassData.null_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.null_reconstruction

/-- info: 'SteklovLean.LocalWeierstrassData.analyticOnNhd_coordinateForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.analyticOnNhd_coordinateForm

/-- info: 'SteklovLean.LocalWeierstrassData.analyticOnNhd_weierstrassF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.analyticOnNhd_weierstrassF

/-- info: 'SteklovLean.LocalWeierstrassData.differentiableAt_weierstrassG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.differentiableAt_weierstrassG

/-- info: 'SteklovLean.LocalWeierstrassData.meromorphicAt_weierstrassG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.meromorphicAt_weierstrassG

/-- info: 'SteklovLean.LocalWeierstrassData.coordinateForm_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.coordinateForm_reconstruction

/-- info: 'SteklovLean.LocalWeierstrassData.coordinateForm_real_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.coordinateForm_real_differential

/-- info: 'SteklovLean.LocalWeierstrassData.nonzero_null_has_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeierstrassData.nonzero_null_has_patch
