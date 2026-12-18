module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.EndAsymptoticData
public import SteklovLean.ComplexModeODE
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# The asymptotic-data quotient on the exact flat full-circle model

FullCircleModes is the real vector space of exact separated flat-cylinder solutions.
This is model-only: no Fourier synthesis, weighted Sobolev bridge, regular-end transfer, or
geometric cut-flux comparison is asserted here.
-/

open scoped Topology

noncomputable section

namespace SteklovLean.FlatEndDataMap

open SteklovLean.CylindricalEnd
open SteklovLean.EndDecay
open SteklovLean.EndAsymptoticData

/-- Enumerate the actual nonnegative Fourier frequencies as the real full-circle mode family:
the zeroth real coefficient, then real/imaginary pairs at frequencies `1,2,...`. -/
def fullCircleModesOfFourier (u : ℝ → AddCircle (2 * Real.pi) → ℂ) : ℕ → ℝ → ℝ :=
  fun k t ↦ if k = 0 then (fourierCoeff (u t) 0).re
    else if Even k then (fourierCoeff (u t) (Int.ofNat (Nat.div (k + 1) 2))).im
    else (fourierCoeff (u t) (Int.ofNat (Nat.div (k + 1) 2))).re

/-- Exact separated solutions of the full-circle flat cylindrical model. -/
def FullCircleModes : Submodule ℝ (ℕ → ℝ → ℝ) where
  carrier := {u | ∀ k, CrossSection.Solves (fullCircleCS.root k) (u k)}
  zero_mem' := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · change Differentiable ℝ (fun _ : ℝ ↦ (0 : ℝ))
      fun_prop
    · change Differentiable ℝ (deriv (fun _ : ℝ ↦ (0 : ℝ)))
      have h : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
        funext t
        exact (hasDerivAt_const t (0 : ℝ)).deriv
      rw [h]
      fun_prop
    · intro t
      simp
  add_mem' := by
    intro u v hu hv k
    have hderiv : deriv ((u + v) k) = deriv (u k) + deriv (v k) := by
      funext t
      simpa only [Pi.add_apply] using deriv_add ((hu k).1 t) ((hv k).1 t)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Pi.add_apply] using (hu k).1.add (hv k).1
    · rw [hderiv]
      exact (hu k).2.1.add (hv k).2.1
    · intro t
      rw [hderiv, deriv_add ((hu k).2.1 t) ((hv k).2.1 t)]
      rw [(hu k).2.2 t, (hv k).2.2 t]
      simp only [Pi.add_apply]
      ring
  smul_mem' := by
    intro a u hu k
    have hderiv : deriv ((a • u) k) = a • deriv (u k) := by
      funext t
      simpa only [Pi.smul_apply] using deriv_const_smul_field a (u k)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Pi.smul_apply] using (hu k).1.const_smul a
    · rw [hderiv]
      exact (hu k).2.1.const_smul a
    · intro t
      rw [hderiv, deriv_const_smul_field, (hu k).2.2 t]
      simp only [Pi.smul_apply]
      ring

/-- The actual coefficient ODE package of a smooth flat harmonic field builds the real
multiplicity-two `FullCircleModes` model.  This is an exact flat Fourier reduction only: it does
not construct the field from a regular end, establish weighted membership, or extract paper data. -/
theorem fullCircleModesOfFourier_mem
    {u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    fullCircleModesOfFourier u ∈ FullCircleModes := by
  intro k
  by_cases hk : k = 0
  · subst k
    have h := SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_mode
      (fun t ↦ (hdata 0 t).1) (fun t ↦ (hdata 0 t).2.1) (fun t ↦ (hdata 0 t).2.2)
    have hfun : fullCircleModesOfFourier u 0 = fun t ↦ (fourierCoeff (u t) 0).re := by
      funext t
      simp [fullCircleModesOfFourier]
    rw [hfun, fullCircleCS_root_zero]
    norm_num at h
    exact h
  by_cases heven : Even k
  · let n : ℤ := Int.ofNat (Nat.div (k + 1) 2)
    have h := SteklovLean.ComplexModeODE.solves_im_of_flatLaplace_mode
      (n := n) (fun t ↦ (hdata n t).1) (fun t ↦ (hdata n t).2.1) (fun t ↦ (hdata n t).2.2)
    have hfun : fullCircleModesOfFourier u k = fun t ↦ (fourierCoeff (u t) n).im := by
      funext t
      simp [fullCircleModesOfFourier, hk, heven, n]
    have hroot : fullCircleCS.root k = (n : ℝ) := by
      rw [fullCircleCS_root]
      change ((Nat.div (k + 1) 2 : ℕ) : ℝ) = _
      simp [n]
    rw [hfun, hroot]
    exact h
  · have h := SteklovLean.ComplexModeODE.solves_re_of_flatLaplace_mode
      (n := Int.ofNat (Nat.div (k + 1) 2))
      (fun t ↦ (hdata (Int.ofNat (Nat.div (k + 1) 2)) t).1)
      (fun t ↦ (hdata (Int.ofNat (Nat.div (k + 1) 2)) t).2.1)
      (fun t ↦ (hdata (Int.ofNat (Nat.div (k + 1) 2)) t).2.2)
    have hfun : fullCircleModesOfFourier u k = fun t ↦
        (fourierCoeff (u t) (Int.ofNat (Nat.div (k + 1) 2))).re := by
      funext t
      simp [fullCircleModesOfFourier, hk, heven]
    have hroot : fullCircleCS.root k = (Int.ofNat (Nat.div (k + 1) 2) : ℝ) := by
      rw [fullCircleCS_root]
      change ((Nat.div (k + 1) 2 : ℕ) : ℝ) = _
      simp
    rw [hfun, hroot]
    exact h

/-- Package the real Fourier coefficients of a smooth flat harmonic field as exact full-circle
model modes.  The hypothesis is precisely the coefficient ODE data; this construction neither
produces such a field from a regular end nor identifies its coefficients with geometric data. -/
def fullCircleModesOfFourierModel
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) : FullCircleModes :=
  ⟨fullCircleModesOfFourier u, fullCircleModesOfFourier_mem hdata⟩

/-- The two simple-root coefficient extractors are additive on differentiable functions. -/
theorem growCoeff_add (c : ℝ) {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    growCoeff c (u + v) = growCoeff c u + growCoeff c v := by
  simp only [growCoeff]
  rw [deriv_add (hu 0) (hv 0)]
  simp only [Pi.add_apply]
  ring

theorem decayCoeff_add (c : ℝ) {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    decayCoeff c (u + v) = decayCoeff c u + decayCoeff c v := by
  simp only [decayCoeff]
  rw [deriv_add (hu 0) (hv 0)]
  simp only [Pi.add_apply]
  ring

theorem growCoeff_smul (c a : ℝ) (u : ℝ → ℝ) :
    growCoeff c (a • u) = a * growCoeff c u := by
  simp only [growCoeff]
  rw [deriv_const_smul_field]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem decayCoeff_smul (c a : ℝ) (u : ℝ → ℝ) :
    decayCoeff c (a • u) = a * decayCoeff c u := by
  simp only [decayCoeff]
  rw [deriv_const_smul_field]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Extract the exact six low-mode coefficients in the order used by OneEndData. -/
def dataMap : FullCircleModes →ₗ[ℝ] OneEndData where
  toFun u :=
    ofPaperCoeffs (u.1 0 0) (deriv (u.1 0) 0)
      (growCoeff 1 (u.1 1)) (decayCoeff 1 (u.1 1))
      (growCoeff 1 (u.1 2)) (decayCoeff 1 (u.1 2))
  map_add' := by
    intro u v
    apply Prod.ext <;> funext i <;> fin_cases i
    · change deriv ((u.1 + v.1) 0) 0 = deriv (u.1 0) 0 + deriv (v.1 0) 0
      simpa only [Pi.add_apply] using deriv_add ((u.2 0).1 0) ((v.2 0).1 0)
    · change growCoeff 1 ((u.1 + v.1) 1) = growCoeff 1 (u.1 1) + growCoeff 1 (v.1 1)
      simpa only [Pi.add_apply] using growCoeff_add 1 (u.2 1).1 (v.2 1).1
    · change growCoeff 1 ((u.1 + v.1) 2) = growCoeff 1 (u.1 2) + growCoeff 1 (v.1 2)
      simpa only [Pi.add_apply] using growCoeff_add 1 (u.2 2).1 (v.2 2).1
    · change (u.1 + v.1) 0 0 = u.1 0 0 + v.1 0 0
      rfl
    · change decayCoeff 1 ((u.1 + v.1) 1) = decayCoeff 1 (u.1 1) + decayCoeff 1 (v.1 1)
      simpa only [Pi.add_apply] using decayCoeff_add 1 (u.2 1).1 (v.2 1).1
    · change decayCoeff 1 ((u.1 + v.1) 2) = decayCoeff 1 (u.1 2) + decayCoeff 1 (v.1 2)
      simpa only [Pi.add_apply] using decayCoeff_add 1 (u.2 2).1 (v.2 2).1
  map_smul' := by
    intro a u
    apply Prod.ext <;> funext i <;> fin_cases i
    · change deriv ((a • u.1) 0) 0 = a * deriv (u.1 0) 0
      simpa only [Pi.smul_apply, smul_eq_mul] using (deriv_const_smul_field (x := 0) a (u.1 0))
    · change growCoeff 1 ((a • u.1) 1) = a * growCoeff 1 (u.1 1)
      simpa only [Pi.smul_apply] using growCoeff_smul 1 a (u.1 1)
    · change growCoeff 1 ((a • u.1) 2) = a * growCoeff 1 (u.1 2)
      simpa only [Pi.smul_apply] using growCoeff_smul 1 a (u.1 2)
    · change (a • u.1) 0 0 = a * u.1 0 0
      rfl
    · change decayCoeff 1 ((a • u.1) 1) = a * decayCoeff 1 (u.1 1)
      simpa only [Pi.smul_apply] using decayCoeff_smul 1 a (u.1 1)
    · change decayCoeff 1 ((a • u.1) 2) = a * decayCoeff 1 (u.1 2)
      simpa only [Pi.smul_apply] using decayCoeff_smul 1 a (u.1 2)

/-- On an actual smooth flat Fourier field, the first coordinate of the model data map is the
zero-mode logarithmic coefficient.  This is only an exact coefficient identity in the flat
model, not the paper's geometric extraction functional. -/
theorem dataMap_fullCircleModesOfFourierModel_growing_zero
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    (dataMap (fullCircleModesOfFourierModel u ut utt hdata)).1 0 =
      deriv (fun t ↦ (fourierCoeff (u t) 0).re) 0 := by
  have hmode : fullCircleModesOfFourier u 0 = fun t ↦ (fourierCoeff (u t) 0).re := by
    funext t
    simp [fullCircleModesOfFourier]
  simp [dataMap, ofPaperCoeffs, fullCircleModesOfFourierModel, hmode]

/-- On an actual smooth flat Fourier field, the second coordinate of the model data map is the
real growing coefficient of the first Fourier mode.  It is not yet a geometric end extraction. -/
theorem dataMap_fullCircleModesOfFourierModel_growing_one_re
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    (dataMap (fullCircleModesOfFourierModel u ut utt hdata)).1 1 =
      growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).re) := by
  have hmode : fullCircleModesOfFourier u 1 = fun t ↦ (fourierCoeff (u t) 1).re := by
    funext t
    simp [fullCircleModesOfFourier, show Nat.div 2 2 = 1 by decide]
  simp [dataMap, ofPaperCoeffs, fullCircleModesOfFourierModel, hmode]

/-- On an actual smooth flat Fourier field, the third coordinate of the model data map is the
imaginary growing coefficient of the first Fourier mode.  It is not yet a geometric end
extraction. -/
theorem dataMap_fullCircleModesOfFourierModel_growing_one_im
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    (dataMap (fullCircleModesOfFourierModel u ut utt hdata)).1 2 =
      growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).im) := by
  have hmode : fullCircleModesOfFourier u 2 = fun t ↦ (fourierCoeff (u t) 1).im := by
    funext t
    simp [fullCircleModesOfFourier, show Nat.div 3 2 = 1 by decide]
  simp [dataMap, ofPaperCoeffs, fullCircleModesOfFourierModel, hmode]

/-- The complete growing half of the flat data map is the three coefficient triple printed in
the harmonic expansion.  This packages only the preceding flat Fourier identities; it neither
constructs a geometric harmonic field nor identifies the result with `Paper1AnalyticInput.q`. -/
theorem dataMap_fullCircleModesOfFourierModel_growing_eq
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    (dataMap (fullCircleModesOfFourierModel u ut utt hdata)).1 =
      ![deriv (fun t ↦ (fourierCoeff (u t) 0).re) 0,
        growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).re),
        growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).im)] := by
  funext i
  fin_cases i
  · simpa using dataMap_fullCircleModesOfFourierModel_growing_zero u ut utt hdata
  · simpa using dataMap_fullCircleModesOfFourierModel_growing_one_re u ut utt hdata
  · simpa using dataMap_fullCircleModesOfFourierModel_growing_one_im u ut utt hdata

/-- The zero solution solves every model mode equation. -/
theorem solves_zero (c : ℝ) : CrossSection.Solves c (fun _ : ℝ ↦ 0) := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · have h : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ 0 := by
      funext t
      exact (hasDerivAt_const t (0 : ℝ)).deriv
    rw [h]
    fun_prop
  · intro t
    simp

/-- The model equation is closed under addition of solutions with the same root. -/
theorem solves_add {c : ℝ} {u v : ℝ → ℝ}
    (hu : CrossSection.Solves c u) (hv : CrossSection.Solves c v) :
    CrossSection.Solves c (u + v) := by
  have hderiv : deriv (u + v) = deriv u + deriv v := by
    funext t
    exact deriv_add (hu.1 t) (hv.1 t)
  refine ⟨hu.1.add hv.1, ?_, ?_⟩
  · rw [hderiv]
    exact hu.2.1.add hv.2.1
  · intro t
    rw [hderiv, deriv_add (hu.2.1 t) (hv.2.1 t), hu.2.2 t, hv.2.2 t]
    simp only [Pi.add_apply]
    ring

/-- The model equation is closed under real scalar multiplication. -/
theorem solves_smul {c a : ℝ} {u : ℝ → ℝ} (hu : CrossSection.Solves c u) :
    CrossSection.Solves c (a • u) := by
  have hderiv : deriv (a • u) = a • deriv u := by
    funext t
    exact deriv_const_smul_field a u
  refine ⟨hu.1.const_smul a, ?_, ?_⟩
  · rw [hderiv]
    exact hu.2.1.const_smul a
  · intro t
    rw [hderiv, deriv_const_smul_field, hu.2.2 t]
    simp only [Pi.smul_apply]
    ring

/-- The positive exponential solves the model equation at its absolute root. -/
theorem solves_expPos (c : ℝ) : CrossSection.Solves c (fun t ↦ Real.exp (c * t)) := by
  have h := solves_expNeg (-c)
  have hfun : (fun t ↦ Real.exp (-(-c) * t)) = fun t ↦ Real.exp (c * t) := by
    funext t
    congr 1
    ring
  rw [hfun] at h
  refine ⟨h.1, h.2.1, ?_⟩
  intro t
  rw [h.2.2 t]
  ring

/-- The exact affine pair of the double root. -/
theorem solves_affine (a b : ℝ) :
    CrossSection.Solves 0 (fun t ↦ a + b * t) := by
  let u : ℝ → ℝ := fun t ↦ a + b * t
  have hderiv : deriv u = fun _ : ℝ ↦ b := by
    funext t
    change deriv (fun s : ℝ ↦ a + b * s) t = b
    have heq : (fun s : ℝ ↦ a + b * s) = (fun _ : ℝ ↦ a) + fun s : ℝ ↦ b * s := by
      funext s
      rfl
    rw [heq]
    simpa only [id_eq, zero_add, mul_one] using ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).deriv
  change CrossSection.Solves 0 u
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · rw [hderiv]
    fun_prop
  · intro t
    rw [hderiv]
    simp

/-- The root-one positive and negative exponentials form an exact model solution. -/
theorem solves_comb_one (A B : ℝ) :
    CrossSection.Solves 1 (fun t ↦ A * Real.exp t + B * Real.exp (-t)) := by
  have hpos : CrossSection.Solves 1 (fun t ↦ Real.exp t) := by
    simpa using solves_expPos 1
  have hneg : CrossSection.Solves 1 (fun t ↦ Real.exp (-t)) := by
    simpa using solves_expNeg 1
  exact solves_add (solves_smul (a := A) hpos) (solves_smul (a := B) hneg)

theorem growCoeff_comb_one (A B : ℝ) :
    growCoeff 1 (fun t ↦ A * Real.exp t + B * Real.exp (-t)) = A := by
  have hderiv : deriv (fun t ↦ A * Real.exp t + B * Real.exp (-t)) 0 = A - B := by
    convert (hasDerivAt_comb A B 1 0).deriv using 1 <;> norm_num
  rw [growCoeff, hderiv]
  norm_num

theorem decayCoeff_comb_one (A B : ℝ) :
    decayCoeff 1 (fun t ↦ A * Real.exp t + B * Real.exp (-t)) = B := by
  have hderiv : deriv (fun t ↦ A * Real.exp t + B * Real.exp (-t)) 0 = A - B := by
    convert (hasDerivAt_comb A B 1 0).deriv using 1 <;> norm_num
  rw [decayCoeff, hderiv]
  norm_num

/-- The derivative of the affine double-root mode is its linear coefficient. -/
theorem deriv_affine (a b t : ℝ) : deriv (fun s : ℝ ↦ a + b * s) t = b := by
  have heq : (fun s : ℝ ↦ a + b * s) = (fun _ : ℝ ↦ a) + fun s : ℝ ↦ b * s := by
    funext s
    rfl
  rw [heq]
  simpa only [id_eq, zero_add, mul_one] using
    ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).deriv

/-- The six coefficient modes, embedded in the exact full-circle model. -/
def headCoeffs (a0 b0 a1 c1 at1 ct1 : ℝ) : FullCircleModes :=
  ⟨fun k ↦
      if k = 0 then fun t ↦ a0 + b0 * t
      else if k = 1 then fun t ↦ a1 * Real.exp t + c1 * Real.exp (-t)
      else if k = 2 then fun t ↦ at1 * Real.exp t + ct1 * Real.exp (-t)
      else 0,
    by
      intro k
      by_cases h0 : k = 0
      · subst k
        simpa [fullCircleCS_root_zero] using solves_affine a0 b0
      by_cases h1 : k = 1
      · subst k
        simpa [h0, fullCircleCS_root_one] using solves_comb_one a1 c1
      by_cases h2 : k = 2
      · subst k
        simpa [h0, h1, fullCircleCS_root_two] using solves_comb_one at1 ct1
      · simp only [h0, h1, h2, ite_false]
        change CrossSection.Solves (fullCircleCS.root k) (fun _ : ℝ ↦ 0)
        exact solves_zero (fullCircleCS.root k)⟩

/-- The model extractor recovers all six coefficients of the explicit head. -/
theorem dataMap_headCoeffs (a0 b0 a1 c1 at1 ct1 : ℝ) :
    dataMap (headCoeffs a0 b0 a1 c1 at1 ct1) =
      ofPaperCoeffs a0 b0 a1 c1 at1 ct1 := by
  apply Prod.ext <;> funext i <;> fin_cases i
  · change deriv (fun t : ℝ ↦ a0 + b0 * t) 0 = b0
    exact deriv_affine a0 b0 0
  · change growCoeff 1 (fun t ↦ a1 * Real.exp t + c1 * Real.exp (-t)) = a1
    exact growCoeff_comb_one a1 c1
  · change growCoeff 1 (fun t ↦ at1 * Real.exp t + ct1 * Real.exp (-t)) = at1
    exact growCoeff_comb_one at1 ct1
  · change (fun t : ℝ ↦ a0 + b0 * t) 0 = a0
    ring
  · change decayCoeff 1 (fun t ↦ a1 * Real.exp t + c1 * Real.exp (-t)) = c1
    exact decayCoeff_comb_one a1 c1
  · change decayCoeff 1 (fun t ↦ at1 * Real.exp t + ct1 * Real.exp (-t)) = ct1
    exact decayCoeff_comb_one at1 ct1

/-- The exact flat-model data extractor is onto the six-dimensional coefficient space. -/
theorem dataMap_surjective : Function.Surjective dataMap := by
  rintro ⟨g, d⟩
  refine ⟨headCoeffs (d 0) (g 0) (g 1) (d 1) (g 2) (d 2), ?_⟩
  rw [dataMap_headCoeffs]
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

/-- The exact full-circle model quotient by zero asymptotic data is the six-coefficient space. -/
noncomputable def quotientKerEquivOneEndData :
    (FullCircleModes ⧸ LinearMap.ker dataMap) ≃ₗ[ℝ] OneEndData :=
  dataMap.quotKerEquivOfSurjective dataMap_surjective

end SteklovLean.FlatEndDataMap

section AxiomCheck

/-- info: 'SteklovLean.FlatEndDataMap.FullCircleModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.FullCircleModes

/-- info: 'SteklovLean.FlatEndDataMap.fullCircleModesOfFourier_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.fullCircleModesOfFourier_mem

/-- info: 'SteklovLean.FlatEndDataMap.fullCircleModesOfFourierModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.fullCircleModesOfFourierModel

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_zero

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_one_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_one_re

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_one_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_one_im

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_fullCircleModesOfFourierModel_growing_eq

/-- info: 'SteklovLean.FlatEndDataMap.growCoeff_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.growCoeff_add

/-- info: 'SteklovLean.FlatEndDataMap.decayCoeff_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.decayCoeff_add

/-- info: 'SteklovLean.FlatEndDataMap.growCoeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.growCoeff_smul

/-- info: 'SteklovLean.FlatEndDataMap.decayCoeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.decayCoeff_smul

/-- info: 'SteklovLean.FlatEndDataMap.dataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap

/-- info: 'SteklovLean.FlatEndDataMap.solves_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_zero

/-- info: 'SteklovLean.FlatEndDataMap.solves_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_add

/-- info: 'SteklovLean.FlatEndDataMap.solves_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_smul

/-- info: 'SteklovLean.FlatEndDataMap.solves_expPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_expPos

/-- info: 'SteklovLean.FlatEndDataMap.solves_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_affine

/-- info: 'SteklovLean.FlatEndDataMap.solves_comb_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.solves_comb_one

/-- info: 'SteklovLean.FlatEndDataMap.growCoeff_comb_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.growCoeff_comb_one

/-- info: 'SteklovLean.FlatEndDataMap.decayCoeff_comb_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.decayCoeff_comb_one

/-- info: 'SteklovLean.FlatEndDataMap.deriv_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.deriv_affine

/-- info: 'SteklovLean.FlatEndDataMap.headCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.headCoeffs

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_headCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_headCoeffs

/-- info: 'SteklovLean.FlatEndDataMap.dataMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.dataMap_surjective

/-- info: 'SteklovLean.FlatEndDataMap.quotientKerEquivOneEndData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataMap.quotientKerEquivOneEndData

end AxiomCheck
