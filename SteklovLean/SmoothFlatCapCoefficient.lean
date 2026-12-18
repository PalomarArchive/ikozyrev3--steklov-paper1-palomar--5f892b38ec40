module

public import SteklovLean.SmoothFermiCapCoefficient

@[expose] public section

/-!
# A cap coefficient with an exactly Euclidean centre

This alternative to the spherical profile is flat on a whole neighborhood of
its pole. For a standard `2π`-periodic angle, the metric there is literally
`dρ² + ρ² dθ²`; this avoids a separate spherical polar-regularity proof.
The smooth extension of the original one-sided Fermi coefficient and the
global gluing of the cap to the article surface remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace SteklovLean.SmoothFlatCapCoefficient

private theorem blend_pos {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 < (1 - t) * a + t * b := by
  by_cases ht : t = 0
  · simp [ht, ha]
  · have htpos : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm ht)
    have hleft : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.le
    have hright : 0 < t * b := mul_pos htpos hb
    linarith

/-- A single smooth interpolation from the arbitrary old Fermi coefficient
to a cylinder, and then to an exactly flat polar disk near its centre. -/
def coefficient (φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition p.1) * φ p +
    Real.smoothTransition p.1 *
      ((1 - Real.smoothTransition (p.1 - 2)) * c +
        Real.smoothTransition (p.1 - 2) * (3 + c - p.1))

theorem smooth (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (coefficient φ c) := by
  unfold coefficient
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hη : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
  have hlinear : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 3 + c - p.1) :=
    (contDiff_const.add contDiff_const).sub contDiff_fst
  exact ((contDiff_const.sub hχ).mul hφ).add
    (hχ.mul (((contDiff_const.sub hη).mul contDiff_const).add
      (hη.mul hlinear)))

/-- The flat-cap interpolation preserves finite joint C3 regularity of its
input coefficient. -/
theorem contDiff_three (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ 3 φ) : ContDiff ℝ 3 (coefficient φ c) := by
  unfold coefficient
  have hχ : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hη : ContDiff ℝ 3
      (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - 2)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_fst.sub contDiff_const)
  have hlinear : ContDiff ℝ 3 (fun p : ℝ × ℝ => 3 + c - p.1) :=
    (contDiff_const.add contDiff_const).sub contDiff_fst
  exact ((contDiff_const.sub hχ).mul hφ).add
    (hχ.mul (((contDiff_const.sub hη).mul contDiff_const).add
      (hη.mul hlinear)))

/-- The same interpolation preserves any specified finite joint order. -/
theorem contDiff_nat (n : ℕ) (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (coefficient φ c) := by
  unfold coefficient
  have hχ : ContDiff ℝ n (fun p : ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hη : ContDiff ℝ n
      (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - 2)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_fst.sub contDiff_const)
  have hlinear : ContDiff ℝ n (fun p : ℝ × ℝ => 3 + c - p.1) :=
    (contDiff_const.add contDiff_const).sub contDiff_fst
  exact ((contDiff_const.sub hχ).mul hφ).add
    (hχ.mul (((contDiff_const.sub hη).mul contDiff_const).add
      (hη.mul hlinear)))

theorem old_side (φ : ℝ × ℝ → ℝ) (c u θ : ℝ) (hu : u ≤ 0) :
    coefficient φ c (u, θ) = φ (u, θ) := by
  have hχ : Real.smoothTransition u = 0 :=
    Real.smoothTransition.zero_of_nonpos hu
  simp [coefficient, hχ]

theorem cylinder (φ : ℝ × ℝ → ℝ) (c u θ : ℝ)
    (hu₀ : 1 ≤ u) (hu₁ : u ≤ 2) :
    coefficient φ c (u, θ) = c := by
  have hχ : Real.smoothTransition u = 1 :=
    Real.smoothTransition.one_of_one_le hu₀
  have hη : Real.smoothTransition (u - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [coefficient, hχ, hη]

theorem flat_region (φ : ℝ × ℝ → ℝ) (c u θ : ℝ) (hu : 3 ≤ u) :
    coefficient φ c (u, θ) = 3 + c - u := by
  have hχ : Real.smoothTransition u = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hη : Real.smoothTransition (u - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [coefficient, hχ, hη]

theorem periodic (φ : ℝ × ℝ → ℝ) (c T u θ : ℝ)
    (hφ : φ (u, θ + T) = φ (u, θ)) :
    coefficient φ c (u, θ + T) = coefficient φ c (u, θ) := by
  simp [coefficient, hφ]

theorem positive {φ : ℝ × ℝ → ℝ} {c u θ : ℝ}
    (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 3 + c)
    (hφ : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < φ (v, θ)) :
    0 < coefficient φ c (u, θ) := by
  let η := Real.smoothTransition (u - 2)
  have hη₀ : 0 ≤ η := Real.smoothTransition.nonneg _
  have hη₁ : η ≤ 1 := Real.smoothTransition.le_one _
  have hinner : 0 < (1 - η) * c + η * (3 + c - u) := by
    by_cases hu : u ≤ 2
    · have hη : η = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [hη, hc]
    · have hu' : u < 3 + c := hu₁
      have hlin : 0 < 3 + c - u := by linarith
      exact blend_pos hc hlin hη₀ hη₁
  have hχ₀ : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg _
  have hχ₁ : Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one _
  by_cases hu : u ≤ 1
  · have hp : 0 < φ (u, θ) := hφ u ⟨hu₀, hu⟩
    exact blend_pos hp hinner hχ₀ hχ₁
  · have hχ : Real.smoothTransition u = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simpa [coefficient, η, hχ] using hinner

theorem pole_zero (φ : ℝ × ℝ → ℝ) (c θ : ℝ) (hc : 0 < c) :
    coefficient φ c (3 + c, θ) = 0 := by
  rw [flat_region φ c _ θ (by linarith)]
  ring

/-- The exact unit-speed Euclidean polar coefficient on an entire punctured
neighborhood of the centre. -/
theorem polar_exact (φ : ℝ × ℝ → ℝ) (c θ ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    coefficient φ c (3 + c - ρ, θ) = ρ := by
  rw [flat_region φ c _ θ (by linarith [hρ.2])]
  ring

/-- The local metric quadratic form is exactly Euclidean in polar
coordinates, once the angular period is normalized to `2π`. -/
theorem polar_metric_quadratic (φ : ℝ × ℝ → ℝ) (c θ ρ a b : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    a ^ 2 + (coefficient φ c (3 + c - ρ, θ) * b) ^ 2 =
      a ^ 2 + (ρ * b) ^ 2 := by
  rw [polar_exact φ c θ ρ hρ]

end SteklovLean.SmoothFlatCapCoefficient

/-- info: 'SteklovLean.SmoothFlatCapCoefficient.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFlatCapCoefficient.smooth

/-- info: 'SteklovLean.SmoothFlatCapCoefficient.contDiff_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFlatCapCoefficient.contDiff_three

/-- info: 'SteklovLean.SmoothFlatCapCoefficient.contDiff_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFlatCapCoefficient.contDiff_nat

/-- info: 'SteklovLean.SmoothFlatCapCoefficient.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFlatCapCoefficient.positive

/-- info: 'SteklovLean.SmoothFlatCapCoefficient.polar_metric_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFlatCapCoefficient.polar_metric_quadratic
