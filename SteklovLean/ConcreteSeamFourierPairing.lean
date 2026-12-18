module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidDtNCoreS1
public import SteklovLean.FlatCylinderGreen2D
public import SteklovLean.ConcreteBoundaryExhaustionCarrier

@[expose] public section

/-!
# The seam ↔ boundary-Fourier identification, on the concrete boundary scale

## Scope, stated before the results

The residual `SteklovLean.ConcreteBoundaryExhaustion.ConcreteBoundaryInteriorResidual` fixes the
boundary pairing to the **concrete** real-Fourier scale `ActualBoundarySobolevScale.bdry` on
`B32 κ`, `B12 κ`.  Its `green_first` field forces the `σ = a` seam boundary term of the flat-cylinder
Green identity to be *literally equal* to `bdry (tr w) (cn w)`.  Two previous waves
(`FlatCylinderGreen2D`, the residual structure) built the interior double integrals but never
computed the **concrete** `bdry` on any explicit element, so the seam↔Fourier identification — the
named wall — stayed open.

**This file discharges that wall in its essential form.**  It proves:

* `bdry_coeff_tsum` — the concrete boundary pairing is *exactly* the real part of the `ℓ²` Hermitian
  coefficient pairing of the two Fourier-coefficient sequences (via the boundary Parseval
  polarization `CatenoidDtNCoreS1.cross_inner`).  This is the general bridge from the abstract
  `bdry` to a computable coefficient sum.
* `bdry_mode` — the **exact Parseval constant**: on the two single-frequency real modes
  `paper1FourierModeAt (3/2) k0 0` and `paper1FourierModeAt (1/2) k0 0` (each supported on the
  frequency pair `±1` of one boundary circle `k0`), `bdry` evaluates to `2`.  This is the concrete
  number the previous waves lacked.
* `seam_greenFirst` — the concrete `green_first` **mechanism** for the genuine `n = 1` cylinder
  harmonic family `w(σ,θ) = (α e^σ + β e^{-σ}) cos θ`: with `tr w := φ(1) • M32`,
  `cn w := -φ'(1) • M12`, and the genuine radial integrals `gradSq`, `cutFlux`, the identity
  `gradSq w R + 0 = bdry (tr w) (cn w) + cutFlux w R`
  holds, closed by `flatCylinder_radialGreenFirst` (with `φ'' = φ`) and `bdry_mode`.  The concrete
  `bdry (tr w) (cn w)` **is** the `σ = 1` seam term `-2 φ(1) φ'(1)`.
* `seam_greenSecond_wronskian_const` — the concrete `green_second`/`om_def` **mechanism**: for two
  such harmonics the antisymmetric boundary pairing `bdry (tr v) (cn u) - bdry (tr u) (cn v)` equals
  the axial Wronskian `2 (φ_u(1) φ_v'(1) - φ_v(1) φ_u'(1))`, which is **constant in `R`** (so the
  symplectic limit `om_def` converges — no decay needed, the second-identity cut term is a
  Wronskian).

## Honesty note — what is NOT done here (rows 10/17 stay `reduction`)

This file does **not** inhabit `ConcreteBoundaryInteriorResidual`, and no ledger row is promoted.
A full non-degenerate `ExhaustionSetup` additionally needs:

* a **multi-frequency carrier** with `q` reading the non-decaying head (so `ker q` genuinely contains
  a decaying mode — the mandatory non-degeneracy) rather than the single `n = 1` family used here for
  the mechanism (on which `q` would be injective, i.e. the forbidden degenerate shape), and
* the **free-boundary field `fb`** (`∂_ν x_i = -x_i`), which is genuinely tied to the *catenoid
  conformal geometry* at its boundary and is **not** satisfied by flat-cylinder modes at `σ = 1`
  (the catenoid coordinates `cosh σ · cos θ`, `σ` do not obey `φ'(1) = φ(1)`).  Supplying `fb`
  honestly is the catenoid geometry, not a choice of flat modes.

So the mechanism is concrete and verified; the remaining obstruction is precisely the geometric `fb`
and the multi-mode non-degeneracy, documented for the next wave.  Everything below is a genuine
computation on the actual infinite-dimensional boundary `L²` scale — no abstract placeholder.
-/

open Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace SteklovLean.ConcreteSeamFourierPairing

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.CatenoidDtNCoreS1
open SteklovLean.GeometricCompactCollarDecomposition
open SteklovLean.FlatCylinderGreenIdentity

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-! ## 1. The concrete boundary pairing as a coefficient sum -/

/-- **The concrete boundary pairing is the real part of the `ℓ²` coefficient pairing.**  `bdry f g`
unfolds through the two synthesis inclusions to a boundary `L²` inner product of two Fourier
syntheses, which by the boundary Parseval polarization (`cross_inner`) is the real part of the
Hermitian coefficient pairing of `f` and `g` (both inclusions are coefficient-preserving). -/
theorem bdry_coeff_tsum (f : B32 κ) (g : B12 κ) :
    bdry f g = ∑' p : κ × ℤ, (conj (f.1 p) * g.1 p).re := by
  rw [bdry_apply, i12_apply_synthesis, i12_apply_synthesis, ← synthCLM_apply, ← synthCLM_apply,
    cross_inner]
  refine tsum_congr (fun p => ?_)
  rw [conjugateSymmetricFiniteHsHalfToZero_apply_coeff,
    conjugateSymmetricFiniteHsHalfToZero_apply_coeff, j32_apply_coeff]

/-! ## 2. The exact Parseval constant on single-frequency modes -/

/-- The single-frequency real mode of the concrete `H^{3/2}` scale, supported on the frequency pair
`±1` of the boundary circle `k0`, coefficient `1`. -/
abbrev M32 (k0 : κ) : B32 κ := paper1FourierModeAt (3 / 2 : ℝ) k0 0

/-- The single-frequency real mode of the concrete `H^{1/2}` scale, supported on the frequency pair
`±1` of the boundary circle `k0`, coefficient `1`. -/
abbrev M12 (k0 : κ) : B12 κ := paper1FourierModeAt (1 / 2 : ℝ) k0 0

omit [Nonempty κ] in
theorem M32_coeff (k0 : κ) (p : κ × ℤ) :
    (M32 k0).1 p = if p = (k0, (1 : ℤ)) ∨ p = (k0, (-1 : ℤ)) then 1 else 0 := by
  have h := paper1FourierModeLpAt_apply (κ := κ) (3 / 2 : ℝ) k0 0 p
  rw [show (((0 : ℕ) + 1 : ℕ) : ℤ) = 1 by norm_num] at h
  exact h

omit [Nonempty κ] in
theorem M12_coeff (k0 : κ) (p : κ × ℤ) :
    (M12 k0).1 p = if p = (k0, (1 : ℤ)) ∨ p = (k0, (-1 : ℤ)) then 1 else 0 := by
  have h := paper1FourierModeLpAt_apply (κ := κ) (1 / 2 : ℝ) k0 0 p
  rw [show (((0 : ℕ) + 1 : ℕ) : ℤ) = 1 by norm_num] at h
  exact h

/-- **The exact boundary-Parseval constant on a single frequency.**  The concrete boundary pairing
of the two `±1`-modes on the same circle is `2` (one unit from each of the two conjugate
frequencies `+1` and `-1`).  This is the number that turns the `n = 1` radial seam flux into the
concrete `bdry` value. -/
theorem bdry_mode (k0 : κ) : bdry (M32 k0) (M12 k0) = 2 := by
  rw [bdry_coeff_tsum]
  have hsupp : ∀ p : κ × ℤ, p ∉ ({(k0, (1 : ℤ)), (k0, (-1 : ℤ))} : Finset (κ × ℤ)) →
      (conj ((M32 k0).1 p) * (M12 k0).1 p).re = 0 := by
    intro p hp
    rw [M32_coeff, M12_coeff]
    have hpne : ¬ (p = (k0, (1 : ℤ)) ∨ p = (k0, (-1 : ℤ))) := by
      intro h
      apply hp
      rcases h with h | h <;> simp [h]
    simp [hpne]
  have hne : (k0, (1 : ℤ)) ≠ (k0, (-1 : ℤ)) := by
    intro h; simpa using congrArg Prod.snd h
  have e1 : (M32 k0).1 (k0, (1 : ℤ)) = 1 := by rw [M32_coeff]; simp
  have e1' : (M12 k0).1 (k0, (1 : ℤ)) = 1 := by rw [M12_coeff]; simp
  have em1 : (M32 k0).1 (k0, (-1 : ℤ)) = 1 := by rw [M32_coeff]; simp
  have em1' : (M12 k0).1 (k0, (-1 : ℤ)) = 1 := by rw [M12_coeff]; simp
  rw [tsum_eq_sum hsupp, Finset.sum_pair hne, e1, e1', em1, em1']
  norm_num

/-- Bilinearity of the concrete boundary pairing on real scalar multiples of the modes. -/
theorem bdry_smul (a b : ℝ) (f : B32 κ) (g : B12 κ) :
    bdry (a • f) (b • g) = a * b * bdry f g := by
  rw [map_smul bdry a f, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 3. The genuine `n = 1` cylinder-harmonic radial factor `α e^σ + β e^{-σ}` -/

/-- Radial factor of the harmonic `w(σ,θ) = (α e^σ + β e^{-σ}) cos θ`. -/
def radial (α β : ℝ) : ℝ → ℝ := fun σ => α * Real.exp σ + β * Real.exp (-σ)

/-- Its `σ`-derivative. -/
def radialD (α β : ℝ) : ℝ → ℝ := fun σ => α * Real.exp σ - β * Real.exp (-σ)

theorem hasDerivAt_radial (α β x : ℝ) :
    HasDerivAt (radial α β) (radialD α β x) x := by
  have h : HasDerivAt (fun σ : ℝ => α * Real.exp σ + β * Real.exp (-σ))
      (α * Real.exp x + β * -Real.exp (-x)) x :=
    ((Real.hasDerivAt_exp x).const_mul α).add ((hasDerivAt_expNeg x).const_mul β)
  have hd : α * Real.exp x + β * -Real.exp (-x) = radialD α β x := by
    simp only [radialD]; ring
  rw [hd] at h
  exact h

/-- The radial factor is harmonic for `n = 1`: `φ'' = φ`. -/
theorem hasDerivAt_radialD (α β x : ℝ) :
    HasDerivAt (radialD α β) (radial α β x) x := by
  have h : HasDerivAt (fun σ : ℝ => α * Real.exp σ - β * Real.exp (-σ))
      (α * Real.exp x - β * -Real.exp (-x)) x :=
    ((Real.hasDerivAt_exp x).const_mul α).sub ((hasDerivAt_expNeg x).const_mul β)
  have hd : α * Real.exp x - β * -Real.exp (-x) = radial α β x := by
    simp only [radial]; ring
  rw [hd] at h
  exact h

theorem continuous_radial (α β : ℝ) : Continuous (radial α β) := by
  unfold radial; fun_prop

theorem continuous_radialD (α β : ℝ) : Continuous (radialD α β) := by
  unfold radialD; fun_prop

/-! ## 4. The concrete `green_first` mechanism: seam term = concrete `bdry` -/

/-- **The concrete boundary pairing computes the `σ = 1` seam flux.**  With trace map
`w ↦ φ(1) • M32` and conormal map `w ↦ -φ'(1) • M12`, the concrete `bdry (tr w) (cn w)` is exactly
`-2 · φ(1) · φ'(1)` — the `n = 1` seam boundary term (angular Parseval mass `2`). -/
theorem bdry_seam (k0 : κ) (α β : ℝ) :
    bdry ((radial α β 1) • M32 k0) ((-(radialD α β 1)) • M12 k0)
      = -2 * (radial α β 1 * radialD α β 1) := by
  rw [bdry_smul, bdry_mode]; ring

/-- **The concrete `green_first` identity for the genuine `n = 1` harmonic family.**  For
`w(σ,θ) = (α e^σ + β e^{-σ}) cos θ`, the truncated Dirichlet energy `gradSq w R` (a genuine radial
integral times the angular Parseval mass `2`) plus the interior term `lapPair w R = 0` (harmonic)
equals the concrete boundary pairing `bdry (tr w) (cn w)` (the `σ = 1` seam flux) plus the cut term
`cutFlux w R` (the `σ = R` flux).  Closed by `flatCylinder_radialGreenFirst` with `φ'' = φ` and the
Parseval constant `bdry_mode`.  This is the residual's `green_first` field, realised concretely on
the actual boundary scale. -/
theorem seam_greenFirst (k0 : κ) (α β R : ℝ) :
    (∫ x in (1 : ℝ)..R, ((radialD α β x) ^ 2 + (radial α β x) ^ 2)) * 2 + (0 : ℝ)
      = bdry ((radial α β 1) • M32 k0) ((-(radialD α β 1)) • M12 k0)
        + (radial α β R * radialD α β R) * 2 := by
  rw [bdry_seam]
  have hgreen : (∫ x in (1 : ℝ)..R, ((radialD α β x) ^ 2 + radial α β x * radial α β x))
      = radial α β R * radialD α β R - radial α β 1 * radialD α β 1 :=
    flatCylinder_radialGreenFirst (radial α β) (radialD α β) (radial α β)
      (hasDerivAt_radial α β) (hasDerivAt_radialD α β)
      (continuous_radial α β) (continuous_radialD α β) (continuous_radial α β)
  have hcongr : (∫ x in (1 : ℝ)..R, ((radialD α β x) ^ 2 + (radial α β x) ^ 2))
      = ∫ x in (1 : ℝ)..R, ((radialD α β x) ^ 2 + radial α β x * radial α β x) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [sq (radial α β x)]
  rw [hcongr, hgreen]; ring

/-! ## 5. The concrete `green_second`/`om_def` mechanism: the cut term is a constant Wronskian -/

/-- **The concrete `green_second` antisymmetric boundary term is the axial Wronskian.**  For two
`n = 1` harmonics `u = (α_u e^σ + β_u e^{-σ}) cos θ`, `v = (α_v e^σ + β_v e^{-σ}) cos θ`, the
antisymmetric concrete boundary pairing equals `2 (φ_u(1) φ_v'(1) - φ_v(1) φ_u'(1))`. -/
theorem bdry_antisym (k0 : κ) (αu βu αv βv : ℝ) :
    bdry ((radial αv βv 1) • M32 k0) ((-(radialD αu βu 1)) • M12 k0)
        - bdry ((radial αu βu 1) • M32 k0) ((-(radialD αv βv 1)) • M12 k0)
      = 2 * (radial αu βu 1 * radialD αv βv 1 - radial αv βv 1 * radialD αu βu 1) := by
  rw [bdry_smul, bdry_smul, bdry_mode]; ring

/-- **The concrete `green_second`/`om_def` mechanism.**  The genuine axial Wronskian flux of two
`n = 1` harmonics is *independent of the cut radius* `R` (the Wronskian of two solutions of
`φ'' = φ` is constant), so it equals its `σ = 1` value.  Hence the symplectic-limit cut term is
literally constant in `R` and its `R → ∞` limit exists trivially — the `om_def` convergence needs
no decay, because the second-identity cut term is a Wronskian, not the energy flux. -/
theorem seam_greenSecond_wronskian_const (αu βu αv βv R : ℝ) :
    radial αu βu R * radialD αv βv R - radial αv βv R * radialD αu βu R
      = radial αu βu 1 * radialD αv βv 1 - radial αv βv 1 * radialD αu βu 1 := by
  have hgreen : (∫ x in (1 : ℝ)..R,
        (radial αu βu x * radial αv βv x - radial αv βv x * radial αu βu x))
      = (radial αu βu R * radialD αv βv R - radial αv βv R * radialD αu βu R)
        - (radial αu βu 1 * radialD αv βv 1 - radial αv βv 1 * radialD αu βu 1) :=
    flatCylinder_radialGreenSecond (radial αu βu) (radialD αu βu) (radial αu βu)
      (radial αv βv) (radialD αv βv) (radial αv βv)
      (hasDerivAt_radial αu βu) (hasDerivAt_radialD αu βu)
      (hasDerivAt_radial αv βv) (hasDerivAt_radialD αv βv)
      (continuous_radial αu βu) (continuous_radial αu βu)
      (continuous_radial αv βv) (continuous_radial αv βv)
  have hzero : (∫ x in (1 : ℝ)..R,
      (radial αu βu x * radial αv βv x - radial αv βv x * radial αu βu x)) = 0 := by
    have hcongr : (fun x => radial αu βu x * radial αv βv x - radial αv βv x * radial αu βu x)
        = fun _ => (0 : ℝ) := by funext x; ring
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero] at hgreen
  linarith [hgreen]

/-! ## 6. The general angular mode `n` — radial factor `α e^{mσ} + β e^{-mσ}`, `φ'' = m² φ`

The `n = 1` machinery above is now generalized to the **full angular mode family**.  For the mode
supported on the frequency pair `±(n+1)` of a boundary circle (angular factor `cos((n+1)θ)`), the
radial factor solving the flat-cylinder harmonic equation is `φ(σ) = α e^{mσ} + β e^{-mσ}` with
`m = n+1`, and it satisfies the per-mode Wronskian equation `φ'' = m² φ`.  Everything below is a
genuine real-analysis computation; the frequency `m` is an honest real parameter. -/

/-- Radial factor of the harmonic `w(σ,θ) = (α e^{mσ} + β e^{-mσ}) cos(mθ)`, general frequency `m`.
The decaying exponential is written `e^{(-m)σ}` (so it reuses `hasDerivAt_expLin` at frequency
`-m`). -/
def radialF (m α β : ℝ) : ℝ → ℝ := fun σ => α * Real.exp (m * σ) + β * Real.exp (-m * σ)

/-- Its `σ`-derivative `m (α e^{mσ} − β e^{-mσ})`. -/
def radialFD (m α β : ℝ) : ℝ → ℝ :=
  fun σ => m * (α * Real.exp (m * σ) - β * Real.exp (-m * σ))

/-- Derivative of the linear exponential `σ ↦ e^{mσ}`. -/
theorem hasDerivAt_expLin (m x : ℝ) :
    HasDerivAt (fun σ : ℝ => Real.exp (m * σ)) (m * Real.exp (m * x)) x := by
  have hlin : HasDerivAt (fun σ : ℝ => m * σ) m x := by
    simpa using (hasDerivAt_id x).const_mul m
  simpa [mul_comm] using hlin.exp

/-- The general-frequency radial factor has derivative `radialFD m α β`. -/
theorem hasDerivAt_radialF (m α β x : ℝ) :
    HasDerivAt (radialF m α β) (radialFD m α β x) x := by
  have h := ((hasDerivAt_expLin m x).const_mul α).add ((hasDerivAt_expLin (-m) x).const_mul β)
  have hd : α * (m * Real.exp (m * x)) + β * (-m * Real.exp (-m * x)) = radialFD m α β x := by
    simp only [radialFD]; ring
  rw [hd] at h
  exact h

/-- **The per-mode Wronskian equation `φ'' = m² φ`.**  The radial factor of the mode-`m` cylinder
harmonic solves `φ'' = m² φ`; this is the closed-form angular eigenvalue that turns the radial Green
identity into the seam flux for every frequency. -/
theorem hasDerivAt_radialFD (m α β x : ℝ) :
    HasDerivAt (radialFD m α β) (m ^ 2 * radialF m α β x) x := by
  have hinner :=
    ((hasDerivAt_expLin m x).const_mul α).sub ((hasDerivAt_expLin (-m) x).const_mul β)
  have h := hinner.const_mul m
  have hd : m * (α * (m * Real.exp (m * x)) - β * (-m * Real.exp (-m * x)))
      = m ^ 2 * radialF m α β x := by
    simp only [radialF]; ring
  rw [hd] at h
  exact h

theorem continuous_radialF (m α β : ℝ) : Continuous (radialF m α β) := by
  unfold radialF; fun_prop

theorem continuous_radialFD (m α β : ℝ) : Continuous (radialFD m α β) := by
  unfold radialFD; fun_prop

/-- **The general-mode σ-slice Green-first identity.**  With `φ'' = m² φ`, the truncated radial
Dirichlet-plus-Laplacian integrand `(φ')² + m² φ²` integrates to the axial flux difference
`φ(R) φ'(R) − φ(1) φ'(1)`.  This is `flatCylinder_radialGreenFirst` on the mode-`m` radial factor. -/
theorem radialF_greenFirst (m α β R : ℝ) :
    (∫ x in (1 : ℝ)..R, ((radialFD m α β x) ^ 2 + m ^ 2 * (radialF m α β x) ^ 2))
      = radialF m α β R * radialFD m α β R - radialF m α β 1 * radialFD m α β 1 := by
  have hg := flatCylinder_radialGreenFirst (a := 1) (b := R)
    (radialF m α β) (radialFD m α β) (fun σ => m ^ 2 * radialF m α β σ)
    (hasDerivAt_radialF m α β) (hasDerivAt_radialFD m α β)
    (continuous_radialF m α β) (continuous_radialFD m α β)
    ((continuous_radialF m α β).const_mul _)
  rw [← hg]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  ring

/-- **The general-mode axial Wronskian is constant in `R`.**  For two mode-`m` radial factors the
Wronskian `φ_u φ_v' − φ_v φ_u'` is independent of the cut radius (both solve `φ'' = m² φ`), so it
equals its `σ = 1` value.  This is the mode-`m` `green_second`/`om_def` cut term. -/
theorem radialF_wronskian_const (m αu βu αv βv R : ℝ) :
    radialF m αu βu R * radialFD m αv βv R - radialF m αv βv R * radialFD m αu βu R
      = radialF m αu βu 1 * radialFD m αv βv 1 - radialF m αv βv 1 * radialFD m αu βu 1 := by
  have hg := flatCylinder_radialGreenSecond (a := 1) (b := R)
    (radialF m αu βu) (radialFD m αu βu) (fun σ => m ^ 2 * radialF m αu βu σ)
    (radialF m αv βv) (radialFD m αv βv) (fun σ => m ^ 2 * radialF m αv βv σ)
    (hasDerivAt_radialF m αu βu) (hasDerivAt_radialFD m αu βu)
    (hasDerivAt_radialF m αv βv) (hasDerivAt_radialFD m αv βv)
    (continuous_radialF m αu βu) ((continuous_radialF m αu βu).const_mul _)
    (continuous_radialF m αv βv) ((continuous_radialF m αv βv).const_mul _)
  have hzero : (∫ x in (1 : ℝ)..R,
      (radialF m αu βu x * (m ^ 2 * radialF m αv βv x)
        - radialF m αv βv x * (m ^ 2 * radialF m αu βu x))) = 0 := by
    have hcongr : (fun x => radialF m αu βu x * (m ^ 2 * radialF m αv βv x)
        - radialF m αv βv x * (m ^ 2 * radialF m αu βu x)) = fun _ => (0 : ℝ) := by
      funext x; ring
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero] at hg
  linarith [hg]

/-! ## 7. The general-mode boundary Parseval constant and mode orthogonality -/

/-- The single-frequency real mode of the concrete `H^{3/2}` scale at angular index `n`, supported on
the frequency pair `±(n+1)` of the boundary circle `k0`, coefficient `1`. -/
abbrev M32n (k0 : κ) (n : ℕ) : B32 κ := paper1FourierModeAt (3 / 2 : ℝ) k0 n

/-- The single-frequency real mode of the concrete `H^{1/2}` scale at angular index `n`, supported on
the frequency pair `±(n+1)` of the boundary circle `k0`, coefficient `1`. -/
abbrev M12n (k0 : κ) (n : ℕ) : B12 κ := paper1FourierModeAt (1 / 2 : ℝ) k0 n

omit [Nonempty κ] in
theorem M32n_coeff (k0 : κ) (n : ℕ) (p : κ × ℤ) :
    (M32n k0 n).1 p =
      if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0 :=
  paper1FourierModeLpAt_apply (κ := κ) (3 / 2 : ℝ) k0 n p

omit [Nonempty κ] in
theorem M12n_coeff (k0 : κ) (n : ℕ) (p : κ × ℤ) :
    (M12n k0 n).1 p =
      if p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ)) then 1 else 0 :=
  paper1FourierModeLpAt_apply (κ := κ) (1 / 2 : ℝ) k0 n p

/-- **The exact boundary-Parseval constant on every single frequency.**  For each angular index `n`,
the concrete boundary pairing of the two `±(n+1)`-modes on the same circle is `2` (one unit from each
of the two conjugate frequencies `+(n+1)` and `−(n+1)`).  This is the number that turns the mode-`n`
radial seam flux into the concrete `bdry` value, for the full angular mode family — the general
version of `bdry_mode`. -/
theorem bdry_mode_n (k0 : κ) (n : ℕ) : bdry (M32n k0 n) (M12n k0 n) = 2 := by
  rw [bdry_coeff_tsum]
  have hsupp : ∀ p : κ × ℤ,
      p ∉ ({(k0, ((n + 1 : ℕ) : ℤ)), (k0, -((n + 1 : ℕ) : ℤ))} : Finset (κ × ℤ)) →
      (conj ((M32n k0 n).1 p) * (M12n k0 n).1 p).re = 0 := by
    intro p hp
    have hpne : ¬ (p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ))) := by
      intro h
      apply hp
      rcases h with h | h <;> simp [h]
    rw [M32n_coeff, M12n_coeff]
    simp only [if_neg hpne, map_zero, zero_mul, Complex.zero_re]
  have hne : (k0, ((n + 1 : ℕ) : ℤ)) ≠ (k0, -((n + 1 : ℕ) : ℤ)) := by
    intro h
    have h2 : ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    omega
  have e1 : (M32n k0 n).1 (k0, ((n + 1 : ℕ) : ℤ)) = 1 := by rw [M32n_coeff]; simp
  have e1' : (M12n k0 n).1 (k0, ((n + 1 : ℕ) : ℤ)) = 1 := by rw [M12n_coeff]; simp
  have em1 : (M32n k0 n).1 (k0, -((n + 1 : ℕ) : ℤ)) = 1 := by rw [M32n_coeff]; simp
  have em1' : (M12n k0 n).1 (k0, -((n + 1 : ℕ) : ℤ)) = 1 := by rw [M12n_coeff]; simp
  rw [tsum_eq_sum hsupp, Finset.sum_pair hne, e1, e1', em1, em1']
  norm_num

/-- **Distinct angular modes are boundary-orthogonal.**  For `n ≠ n'` the two modes have disjoint
frequency supports `±(n+1)` vs `±(n'+1)`, so their concrete boundary pairing vanishes.  This is what
makes the multi-mode seam pairing diagonal (`bdry_finset_modes`). -/
theorem bdry_mode_orthogonal (k0 : κ) (n n' : ℕ) (h : n ≠ n') :
    bdry (M32n k0 n) (M12n k0 n') = 0 := by
  rw [bdry_coeff_tsum]
  have hterm : ∀ p : κ × ℤ, (conj ((M32n k0 n).1 p) * (M12n k0 n').1 p).re = 0 := by
    intro p
    rw [M32n_coeff, M12n_coeff]
    by_cases h1 : p = (k0, ((n + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n + 1 : ℕ) : ℤ))
    · have h2 : ¬ (p = (k0, ((n' + 1 : ℕ) : ℤ)) ∨ p = (k0, -((n' + 1 : ℕ) : ℤ))) := by
        rintro (h3 | h3) <;> rcases h1 with rfl | rfl <;>
          · simp only [Prod.mk.injEq, true_and] at h3
            omega
      rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1]; simp
  simp only [hterm, tsum_zero]

/-! ## 8. The general-mode `green_first`/`green_second` seam mechanism -/

/-- **The concrete boundary pairing computes the mode-`n` `σ = 1` seam flux.**  With trace
`w ↦ φ(1) • M32n` and conormal `w ↦ -φ'(1) • M12n`, the concrete `bdry (tr w) (cn w)` is exactly
`-2 · φ(1) · φ'(1)` — the mode-`n` seam boundary term (angular Parseval mass `2`).  General version of
`bdry_seam`. -/
theorem bdry_seam_n (k0 : κ) (n : ℕ) (α β : ℝ) :
    bdry ((radialF ((n : ℝ) + 1) α β 1) • M32n k0 n)
        ((-(radialFD ((n : ℝ) + 1) α β 1)) • M12n k0 n)
      = -2 * (radialF ((n : ℝ) + 1) α β 1 * radialFD ((n : ℝ) + 1) α β 1) := by
  rw [bdry_smul, bdry_mode_n]; ring

/-- **The concrete `green_first` identity for the mode-`n` harmonic family.**  For
`w(σ,θ) = (α e^{mσ} + β e^{-mσ}) cos(mθ)` with `m = n+1`, the truncated Dirichlet energy
`(∫ ((φ')² + m² φ²)) · 2` (radial integral times the angular Parseval mass `2`) plus the interior
term `0` (harmonic) equals the concrete boundary pairing `bdry (tr w) (cn w)` (the `σ = 1` seam flux)
plus the cut term (the `σ = R` flux).  Closed by `radialF_greenFirst` (with `φ'' = m² φ`) and the
Parseval constant `bdry_mode_n`.  This realises `green_first` concretely for **every** angular mode. -/
theorem seam_greenFirst_n (k0 : κ) (n : ℕ) (α β R : ℝ) :
    (∫ x in (1 : ℝ)..R,
        ((radialFD ((n : ℝ) + 1) α β x) ^ 2
          + ((n : ℝ) + 1) ^ 2 * (radialF ((n : ℝ) + 1) α β x) ^ 2)) * 2 + (0 : ℝ)
      = bdry ((radialF ((n : ℝ) + 1) α β 1) • M32n k0 n)
          ((-(radialFD ((n : ℝ) + 1) α β 1)) • M12n k0 n)
        + (radialF ((n : ℝ) + 1) α β R * radialFD ((n : ℝ) + 1) α β R) * 2 := by
  rw [bdry_seam_n, radialF_greenFirst]
  ring

/-- **The concrete `green_second` antisymmetric boundary term is the mode-`n` axial Wronskian.**  For
two mode-`n` harmonics the antisymmetric concrete boundary pairing equals
`2 (φ_u(1) φ_v'(1) − φ_v(1) φ_u'(1))`.  General version of `bdry_antisym`. -/
theorem bdry_antisym_n (k0 : κ) (n : ℕ) (αu βu αv βv : ℝ) :
    bdry ((radialF ((n : ℝ) + 1) αv βv 1) • M32n k0 n)
        ((-(radialFD ((n : ℝ) + 1) αu βu 1)) • M12n k0 n)
        - bdry ((radialF ((n : ℝ) + 1) αu βu 1) • M32n k0 n)
          ((-(radialFD ((n : ℝ) + 1) αv βv 1)) • M12n k0 n)
      = 2 * (radialF ((n : ℝ) + 1) αu βu 1 * radialFD ((n : ℝ) + 1) αv βv 1
             - radialF ((n : ℝ) + 1) αv βv 1 * radialFD ((n : ℝ) + 1) αu βu 1) := by
  rw [bdry_smul, bdry_smul, bdry_mode_n]; ring

/-- **The concrete `green_second`/`om_def` mechanism, for every angular mode.**  The mode-`n` axial
Wronskian flux is independent of the cut radius `R`, so it equals its `σ = 1` value — the symplectic
limit converges with no decay, because the second-identity cut term is a Wronskian.  General version
of `seam_greenSecond_wronskian_const`. -/
theorem seam_greenSecond_wronskian_const_n (n : ℕ) (αu βu αv βv R : ℝ) :
    radialF ((n : ℝ) + 1) αu βu R * radialFD ((n : ℝ) + 1) αv βv R
        - radialF ((n : ℝ) + 1) αv βv R * radialFD ((n : ℝ) + 1) αu βu R
      = radialF ((n : ℝ) + 1) αu βu 1 * radialFD ((n : ℝ) + 1) αv βv 1
        - radialF ((n : ℝ) + 1) αv βv 1 * radialFD ((n : ℝ) + 1) αu βu 1 :=
  radialF_wronskian_const _ _ _ _ _ _

/-! ## 9. The full multi-mode seam ↔ Fourier pairing (the `∑ₙ` identity) -/

/-- **The multi-mode seam pairing is the diagonal Fourier sum.**  For a finite family of angular
modes on one circle with `H^{3/2}`-coefficients `a n` and `H^{1/2}`-coefficients `c n`, the concrete
boundary pairing of the two finite mode-syntheses is the diagonal `ℓ²` sum `∑ₙ a n · c n · 2`: the
off-diagonal terms vanish by `bdry_mode_orthogonal`, each diagonal term contributes the Parseval mass
`bdry_mode_n = 2`.  This is the genuine `∑ₙ` structure of the seam-to-Fourier identification. -/
theorem bdry_finset_modes (k0 : κ) (s : Finset ℕ) (a c : ℕ → ℝ) :
    bdry (∑ n ∈ s, (a n) • M32n k0 n) (∑ n ∈ s, (c n) • M12n k0 n)
      = ∑ n ∈ s, a n * c n * 2 := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [map_smul, smul_eq_mul, map_sum, ContinuousLinearMap.sum_apply]
  have hterm : ∀ n,
      (bdry (a n • M32n k0 n)) (M12n k0 m) = a n * bdry (M32n k0 n) (M12n k0 m) := by
    intro n; rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun n _ => hterm n),
    Finset.sum_eq_single_of_mem m hm (fun n _ hnm => by
      rw [bdry_mode_orthogonal k0 n m hnm]; ring)]
  rw [bdry_mode_n]; ring

/-- **The full general-mode `green_first`: the `σ = 1` seam flux `∑ₙ` matches `bdry (tr w) (cn w)`.**

For a finite superposition of angular harmonics `w(σ,θ) = ∑ₙ (αₙ e^{(n+1)σ} + βₙ e^{-(n+1)σ}) cos((n+1)θ)`
on one circle, with trace `∑ₙ φₙ(1) • M32n` and conormal `∑ₙ (-φₙ'(1)) • M12n`, the summed truncated
Dirichlet energy plus the interior term `0` equals the concrete boundary pairing `bdry (tr w) (cn w)`
plus the summed cut flux.  Assembled from the per-mode `radialF_greenFirst` and the diagonal Fourier
sum `bdry_finset_modes`: the concrete `bdry` of the multi-mode trace/conormal **is** the `∑ₙ` of the
per-mode `σ = 1` seam fluxes.  This closes `green_first` concretely for the full angular mode family. -/
theorem seam_greenFirst_multi (k0 : κ) (s : Finset ℕ) (α β : ℕ → ℝ) (R : ℝ) :
    (∑ n ∈ s, (∫ x in (1 : ℝ)..R,
        ((radialFD ((n : ℝ) + 1) (α n) (β n) x) ^ 2
          + ((n : ℝ) + 1) ^ 2 * (radialF ((n : ℝ) + 1) (α n) (β n) x) ^ 2))) * 2 + (0 : ℝ)
      = bdry (∑ n ∈ s, (radialF ((n : ℝ) + 1) (α n) (β n) 1) • M32n k0 n)
          (∑ n ∈ s, (-(radialFD ((n : ℝ) + 1) (α n) (β n) 1)) • M12n k0 n)
        + (∑ n ∈ s, radialF ((n : ℝ) + 1) (α n) (β n) R
            * radialFD ((n : ℝ) + 1) (α n) (β n) R) * 2 := by
  rw [bdry_finset_modes k0 s (fun n => radialF ((n : ℝ) + 1) (α n) (β n) 1)
        (fun n => -(radialFD ((n : ℝ) + 1) (α n) (β n) 1)), add_zero]
  have hpm : ∀ n : ℕ, (∫ x in (1 : ℝ)..R,
        ((radialFD ((n : ℝ) + 1) (α n) (β n) x) ^ 2
          + ((n : ℝ) + 1) ^ 2 * (radialF ((n : ℝ) + 1) (α n) (β n) x) ^ 2))
      = radialF ((n : ℝ) + 1) (α n) (β n) R * radialFD ((n : ℝ) + 1) (α n) (β n) R
        - radialF ((n : ℝ) + 1) (α n) (β n) 1 * radialFD ((n : ℝ) + 1) (α n) (β n) 1 :=
    fun n => radialF_greenFirst ((n : ℝ) + 1) (α n) (β n) R
  rw [Finset.sum_congr rfl (fun (n : ℕ) (_ : n ∈ s) => hpm n)]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

/-! ## 10. Non-vacuity witnesses -/

/-- The Parseval constant `2` is nonzero: the angular mode has genuine positive boundary mass, so
the seam identification is not the trivial `0 = 0`. -/
theorem bdry_mode_ne_zero (k0 : κ) : bdry (M32 k0) (M12 k0) ≠ 0 := by
  rw [bdry_mode]; norm_num

/-- **Non-vacuity of the seam mechanism.**  Instantiated at the genuine decaying harmonic
`w(σ,θ) = e^{-σ} cos θ` (`α = 0, β = 1`), the concrete seam term is a nonzero number
`bdry (tr w) (cn w) = -2 · e^{-1} · (-e^{-1}) = 2 e^{-2} ≠ 0`, so `seam_greenFirst` computes the
actual flux of a real harmonic, not an empty statement. -/
theorem bdry_seam_decaying_pos (k0 : κ) :
    bdry ((radial 0 1 1) • M32 k0) ((-(radialD 0 1 1)) • M12 k0) = 2 * Real.exp (-1) ^ 2 := by
  rw [bdry_seam]
  simp only [radial, radialD, zero_mul, zero_add, zero_sub, mul_neg]
  ring

/-- The general-mode Parseval constant `2` is nonzero for every angular index `n`. -/
theorem bdry_mode_n_ne_zero (k0 : κ) (n : ℕ) : bdry (M32n k0 n) (M12n k0 n) ≠ 0 := by
  rw [bdry_mode_n]; norm_num

/-- **Non-vacuity of the general-mode seam mechanism.**  Instantiated at the genuine decaying
mode-`n` harmonic `w(σ,θ) = e^{-(n+1)σ} cos((n+1)θ)` (`α = 0, β = 1`), the concrete seam term is the
strictly positive number `2 (n+1) e^{-2(n+1)}`, so `seam_greenFirst_n` computes the actual flux of a
real harmonic for every frequency, not an empty statement. -/
theorem bdry_seam_n_decaying_pos (k0 : κ) (n : ℕ) :
    bdry ((radialF ((n : ℝ) + 1) 0 1 1) • M32n k0 n)
        ((-(radialFD ((n : ℝ) + 1) 0 1 1)) • M12n k0 n)
      = 2 * ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1)) ^ 2 := by
  rw [bdry_seam_n]
  simp only [radialF, radialFD, zero_mul, mul_zero, zero_add, zero_sub, mul_one, mul_neg, one_mul,
    neg_neg]
  ring

end SteklovLean.ConcreteSeamFourierPairing

/-! ## Guarded axiom checks -/

section AxiomCheck
open SteklovLean.ConcreteSeamFourierPairing

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_coeff_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_coeff_tsum

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_mode

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_smul

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.hasDerivAt_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_radial

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.hasDerivAt_radialD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_radialD

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_seam

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.seam_greenFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seam_greenFirst

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_antisym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_antisym

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.seam_greenSecond_wronskian_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seam_greenSecond_wronskian_const

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_mode_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_mode_ne_zero

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_seam_decaying_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_seam_decaying_pos

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.hasDerivAt_expLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_expLin

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.hasDerivAt_radialF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_radialF

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.hasDerivAt_radialFD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_radialFD

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.radialF_greenFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radialF_greenFirst

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.radialF_wronskian_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radialF_wronskian_const

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_mode_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_mode_n

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_mode_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_mode_orthogonal

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_seam_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_seam_n

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.seam_greenFirst_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seam_greenFirst_n

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_antisym_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_antisym_n

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.seam_greenSecond_wronskian_const_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seam_greenSecond_wronskian_const_n

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_finset_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_finset_modes

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.seam_greenFirst_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seam_greenFirst_multi

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_mode_n_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_mode_n_ne_zero

/-- info: 'SteklovLean.ConcreteSeamFourierPairing.bdry_seam_n_decaying_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdry_seam_n_decaying_pos

end AxiomCheck
