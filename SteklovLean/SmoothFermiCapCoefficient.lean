module

public import SteklovLean.SmoothSphericalCapProfile
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Smooth positive interpolation of a Fermi collar coefficient

The arbitrary original coefficient `φ` is retained on the old side `u ≤ 0`.
On the new side the coefficient becomes a cylinder and then the round-sphere
profile in a unit-speed radial coordinate. For the polar tip to be a smooth
point, `θ` must be a standard `2π`-periodic radian coordinate; the periodicity
theorem below is more general and does not assert polar regularity. The
hypothesis of a smooth extension of `φ` to a full real product
is explicit; constructing it from a half-collar is a separate obligation.
This file concerns only the local metric coefficient, not the global manifold.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff
open Filter
open scoped Topology

namespace SteklovLean.SmoothFermiCapCoefficient

open SmoothSphericalCapProfile

/-- The `du² + coefficient² dθ²` warping coefficient on the new collar. -/
def coefficient (φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition p.1) * φ p +
    Real.smoothTransition p.1 * profile c ((p.1 - 1) / c)

theorem smooth (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (coefficient φ c) := by
  unfold coefficient
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun p : ℝ × ℝ => profile c ((p.1 - 1) / c)) :=
    (SmoothSphericalCapProfile.smooth c).comp
      ((contDiff_fst.sub contDiff_const).div_const c)
  exact ((contDiff_const.sub hχ).mul hφ).add (hχ.mul hp)

theorem old_side (φ : ℝ × ℝ → ℝ) (c u θ : ℝ) (hu : u ≤ 0) :
    coefficient φ c (u, θ) = φ (u, θ) := by
  have hχ : Real.smoothTransition u = 0 :=
    Real.smoothTransition.zero_of_nonpos hu
  simp [coefficient, hχ]

theorem cylindrical (φ : ℝ × ℝ → ℝ) (c u θ : ℝ)
    (hc : 0 < c) (hu₀ : 1 ≤ u) (hu₁ : u ≤ 1 + c / 4) :
    coefficient φ c (u, θ) = c := by
  have hχ : Real.smoothTransition u = 1 :=
    Real.smoothTransition.one_of_one_le hu₀
  rw [coefficient, hχ]
  have hprof : profile c ((u - 1) / c) = c :=
    SmoothSphericalCapProfile.cylinder c ((u - 1) / c)
      ((div_le_iff₀ hc).mpr (by linarith))
  simp [hprof]

theorem spherical (φ : ℝ × ℝ → ℝ) (c u θ : ℝ)
    (hc : 0 < c) (hu : 1 + c / 2 ≤ u) :
    coefficient φ c (u, θ) = c * Real.cos ((u - 1) / c) := by
  have hχ : Real.smoothTransition u = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [coefficient, hχ]
  have hprof : profile c ((u - 1) / c) = c * Real.cos ((u - 1) / c) :=
    SmoothSphericalCapProfile.sphere c ((u - 1) / c)
      ((le_div_iff₀ hc).mpr (by linarith))
  simp [hprof]

/-- In polar distance from the pole the final region is exactly a round
spherical cap of radius `c`, with no conical rescaling. -/
theorem spherical_polar (φ : ℝ × ℝ → ℝ) (c u θ : ℝ)
    (hc : 0 < c) (hu : 1 + c / 2 ≤ u) :
    coefficient φ c (u, θ) =
      c * Real.sin ((1 + c * (Real.pi / 2) - u) / c) := by
  rw [spherical φ c u θ hc hu]
  have harg : (u - 1) / c =
      Real.pi / 2 - (1 + c * (Real.pi / 2) - u) / c := by
    field_simp
    ring
  rw [harg, Real.cos_pi_div_two_sub]

theorem pole_zero (φ : ℝ × ℝ → ℝ) (c θ : ℝ) (hc : 0 < c) :
    coefficient φ c (1 + c * (Real.pi / 2), θ) = 0 := by
  have hπ : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hu : 1 + c / 2 ≤ 1 + c * (Real.pi / 2) := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hπ)]
  rw [spherical φ c _ θ hc hu]
  have harg : (1 + c * (Real.pi / 2) - 1) / c = Real.pi / 2 := by
    field_simp
    ring
  rw [harg, Real.cos_pi_div_two, mul_zero]

/-- The circumference-to-radius slope of the corrected spherical profile is
one before multiplying by the angular period. -/
theorem spherical_slope_at_pole (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ρ : ℝ => c * Real.sin (ρ / c) / ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hsinc : Tendsto (fun ρ : ℝ => Real.sinc (ρ / c))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (fun ρ : ℝ => Real.sinc (ρ / c)) :=
      Real.continuous_sinc.comp (continuous_id.div_const c)
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply hsinc.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : ρ ≠ 0 := ne_of_gt hρ
  rw [Real.sinc_of_ne_zero (div_ne_zero hρ' hc.ne')]
  field_simp

/-- At angular period `2π` the infinitesimal circumference divided by polar
distance is exactly `2π`, ruling out the cone-angle defect of the old formula. -/
theorem spherical_circumference_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ρ : ℝ => (2 * Real.pi) *
      (c * Real.sin (ρ / c) / ρ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
  simpa using tendsto_const_nhds.mul (spherical_slope_at_pole c hc)

/-- The same unit polar slope holds for the constructed coefficient itself,
on the actual final collar just below its pole. -/
theorem coefficient_slope_at_pole (φ : ℝ × ℝ → ℝ) (c θ : ℝ) (hc : 0 < c) :
    Tendsto (fun ρ : ℝ =>
      coefficient φ c (1 + c * (Real.pi / 2) - ρ, θ) / ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  apply (spherical_slope_at_pole c hc).congr'
  have hδ : 0 < c * ((Real.pi - 1) / 2) :=
    mul_pos hc (by linarith [Real.two_le_pi])
  filter_upwards [((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)]
    with ρ hρ
  have hu : 1 + c / 2 ≤ 1 + c * (Real.pi / 2) - ρ := by
    nlinarith
  rw [spherical_polar φ c _ θ hc hu]
  congr 1
  have harg : (1 + c * (Real.pi / 2) -
      (1 + c * (Real.pi / 2) - ρ)) / c = ρ / c := by ring
  rw [harg]

/-- With a standard `2π`-periodic angle, this is the infinitesimal circle
length divided by polar distance for the actual interpolated coefficient. -/
theorem coefficient_circumference_ratio (φ : ℝ × ℝ → ℝ)
    (c θ : ℝ) (hc : 0 < c) :
    Tendsto (fun ρ : ℝ => (2 * Real.pi) *
      (coefficient φ c (1 + c * (Real.pi / 2) - ρ, θ) / ρ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
  simpa using tendsto_const_nhds.mul (coefficient_slope_at_pole φ c θ hc)

theorem periodic (φ : ℝ × ℝ → ℝ) (c T u θ : ℝ)
    (hφ : φ (u, θ + T) = φ (u, θ)) :
    coefficient φ c (u, θ + T) = coefficient φ c (u, θ) := by
  simp [coefficient, hφ]

theorem positive {φ : ℝ × ℝ → ℝ} {c u θ : ℝ}
    (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 1 + c * (Real.pi / 2))
    (hφ : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < φ (v, θ)) :
    0 < coefficient φ c (u, θ) := by
  by_cases hu : 1 ≤ u
  · have hχ : Real.smoothTransition u = 1 :=
      Real.smoothTransition.one_of_one_le hu
    have ht₀ : 0 ≤ (u - 1) / c := div_nonneg (by linarith) hc.le
    have ht₁ : (u - 1) / c < Real.pi / 2 :=
      (div_lt_iff₀ hc).mpr (by nlinarith)
    simpa [coefficient, hχ] using
      SmoothSphericalCapProfile.positive hc ht₀ ht₁
  · have hu' : u ≤ 1 := le_of_lt (lt_of_not_ge hu)
    have hp : 0 < φ (u, θ) := hφ u ⟨hu₀, hu'⟩
    have hprof : profile c ((u - 1) / c) = c :=
      SmoothSphericalCapProfile.cylinder c ((u - 1) / c)
        ((div_le_iff₀ hc).mpr (by linarith))
    have hχ₀ : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg _
    have hχ₁ : Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one _
    by_cases hχ : Real.smoothTransition u = 0
    · simp [coefficient, hχ, hp]
    · have hχpos : 0 < Real.smoothTransition u :=
        lt_of_le_of_ne hχ₀ (Ne.symm hχ)
      rw [coefficient, hprof]
      have hprod : 0 < Real.smoothTransition u * c := mul_pos hχpos hc
      have hleft : 0 ≤ (1 - Real.smoothTransition u) * φ (u, θ) :=
        mul_nonneg (by linarith) hp.le
      linarith

/-- The local warped metric has a strictly positive quadratic form away from
the polar point, where the angular coordinate itself degenerates. -/
theorem metricQuadratic_pos {φ : ℝ × ℝ → ℝ} {c u θ : ℝ}
    (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 1 + c * (Real.pi / 2))
    (hφ : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < φ (v, θ))
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    0 < v.1 ^ 2 + (coefficient φ c (u, θ) * v.2) ^ 2 := by
  have hcoeff := positive hc hu₀ hu₁ hφ
  by_cases ha : v.1 = 0
  · have hb : v.2 ≠ 0 := by
      intro hz
      exact hv (Prod.ext ha hz)
    have hmul : coefficient φ c (u, θ) * v.2 ≠ 0 :=
      mul_ne_zero hcoeff.ne' hb
    have hs : 0 < (coefficient φ c (u, θ) * v.2) ^ 2 := sq_pos_of_ne_zero hmul
    nlinarith
  · have hs : 0 < v.1 ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg (coefficient φ c (u, θ) * v.2)]

end SteklovLean.SmoothFermiCapCoefficient

/-- info: 'SteklovLean.SmoothFermiCapCoefficient.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFermiCapCoefficient.smooth

/-- info: 'SteklovLean.SmoothFermiCapCoefficient.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFermiCapCoefficient.positive

/-- info: 'SteklovLean.SmoothFermiCapCoefficient.metricQuadratic_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFermiCapCoefficient.metricQuadratic_pos

/-- info: 'SteklovLean.SmoothFermiCapCoefficient.spherical_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFermiCapCoefficient.spherical_polar

/-- info: 'SteklovLean.SmoothFermiCapCoefficient.coefficient_slope_at_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFermiCapCoefficient.coefficient_slope_at_pole
