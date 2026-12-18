module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# A smooth cylindrical-to-spherical warping profile

This is the one-dimensional interpolation needed in a Riemannian cap. The
argument `t` is dimensionless: the radial metric is `c² dt²`, with warping
coefficient `c cos t` near the pole. In a unit-speed Fermi coordinate `u`,
the profile must be evaluated at `(u-u₀)/c`, with a `2π`-periodic radian angle.
The function is cylindrical near the incoming seam and exactly spherical near
the pole with this angular normalization. The separate geometric
obligations are to extend the given Fermi
collar smoothly to the cylinder, glue the underlying surfaces, and identify
the polar metric at the pole.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace SteklovLean.SmoothSphericalCapProfile

/-- The dimensionless smooth transition from a cylinder to a round cap. -/
def profile (c t : ℝ) : ℝ :=
  c * ((1 - Real.smoothTransition (4 * t - 1)) +
    Real.smoothTransition (4 * t - 1) * Real.cos t)

theorem smooth (c : ℝ) : ContDiff ℝ ∞ (profile c) := by
  unfold profile
  have hχ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t - 1)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact contDiff_const.mul ((contDiff_const.sub hχ).add (hχ.mul Real.contDiff_cos))

theorem cylinder (c t : ℝ) (ht : t ≤ 1 / 4) : profile c t = c := by
  have hχ : Real.smoothTransition (4 * t - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [profile, hχ]

theorem sphere (c t : ℝ) (ht : 1 / 2 ≤ t) : profile c t = c * Real.cos t := by
  have hχ : Real.smoothTransition (4 * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [profile, hχ]

theorem positive {c t : ℝ} (hc : 0 < c) (ht₀ : 0 ≤ t)
    (ht₁ : t < Real.pi / 2) : 0 < profile c t := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₁⟩
  have hχ₀ : 0 ≤ Real.smoothTransition (4 * t - 1) :=
    Real.smoothTransition.nonneg _
  have hχ₁ : Real.smoothTransition (4 * t - 1) ≤ 1 :=
    Real.smoothTransition.le_one _
  by_cases hχ : Real.smoothTransition (4 * t - 1) = 0
  · rw [profile, hχ]
    simp [hc]
  · have hχpos : 0 < Real.smoothTransition (4 * t - 1) :=
      lt_of_le_of_ne hχ₀ (Ne.symm hχ)
    unfold profile
    apply mul_pos hc
    have hprod : 0 < Real.smoothTransition (4 * t - 1) * Real.cos t :=
      mul_pos hχpos hcos
    linarith

end SteklovLean.SmoothSphericalCapProfile

/-- info: 'SteklovLean.SmoothSphericalCapProfile.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothSphericalCapProfile.smooth

/-- info: 'SteklovLean.SmoothSphericalCapProfile.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothSphericalCapProfile.positive
