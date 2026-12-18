module

public import SteklovLean.FlatCapSmoothOverlap

@[expose] public section

/-!
# The warping coefficient on the entire intrinsic cap

The coordinate radius is `ρ = 3 + c - u`. Thus the full attached cap occupies
`0 ≤ ρ ≤ 3+c`, whereas only its central part `0 ≤ ρ ≤ c` is flat. This file
keeps the variable Fermi-to-cylinder-to-flat coefficient on the outer annulus.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.FlatCapFullWarping

open SmoothFlatCapCoefficient

def outerRadius (c : ℝ) : ℝ := 3 + c

/-- The original interpolated Fermi coefficient expressed in inward radial
coordinates from the collapsed center. -/
def radialCoefficient (φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  coefficient φ c (outerRadius c - p.1, p.2)

theorem smooth_radialCoefficient (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (radialCoefficient φ c) := by
  have hcoord : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2)) := by
    fun_prop
  exact (smooth φ c hφ).comp hcoord

/-- The complete cap annulus has a positive angular coefficient until its
outer Fermi seam, provided the original coefficient is positive there. -/
theorem radialCoefficient_pos {φ : ℝ × ℝ → ℝ} {c ρ θ : ℝ}
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρR : ρ < outerRadius c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < φ (u, θ)) :
    0 < radialCoefficient φ c (ρ, θ) := by
  change ρ < 3 + c at hρR
  apply positive hc (by simp only [outerRadius]; linarith)
    (by simp only [outerRadius]; linarith) hφ

/-- On its actual terminal disk, the coefficient is the Euclidean radius. -/
theorem radialCoefficient_flat (φ : ℝ × ℝ → ℝ) (c ρ θ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    radialCoefficient φ c (ρ, θ) = ρ := by
  exact polar_exact φ c θ ρ hρ

/-- At the outer seam the interpolated coefficient is exactly the old Fermi
coefficient at `u=0`, including its angular dependence. -/
theorem radialCoefficient_outer_seam (φ : ℝ × ℝ → ℝ) (c θ : ℝ) :
    radialCoefficient φ c (outerRadius c, θ) = φ (0, θ) := by
  simpa [radialCoefficient, outerRadius] using old_side φ c 0 θ le_rfl

/-- Periodicity is inherited from the original collar without replacing its
angular profile by a round boundary circle. -/
theorem radialCoefficient_periodic (φ : ℝ × ℝ → ℝ) (c ρ θ : ℝ)
    (hφ : φ (outerRadius c - ρ, θ + 2 * Real.pi) =
      φ (outerRadius c - ρ, θ)) :
    radialCoefficient φ c (ρ, θ + 2 * Real.pi) =
      radialCoefficient φ c (ρ, θ) := by
  exact periodic φ c (2 * Real.pi) _ θ hφ

/-- The same nonround warping coefficient on the genuine angular circle. -/
def radialCircleCoefficient (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (ρ : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  (show Function.Periodic (fun θ : ℝ => radialCoefficient φ c (ρ, θ))
      (2 * Real.pi) from
    fun θ => radialCoefficient_periodic φ c ρ θ (hper _ θ)).lift

@[simp] theorem radialCircleCoefficient_coe (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (ρ θ : ℝ) :
    radialCircleCoefficient φ c hper ρ (θ : AddCircle (2 * Real.pi)) =
      radialCoefficient φ c (ρ, θ) := by
  exact (show Function.Periodic (fun θ : ℝ => radialCoefficient φ c (ρ, θ))
      (2 * Real.pi) from
    fun θ => radialCoefficient_periodic φ c ρ θ (hper _ θ)).lift_coe θ

def radialCylinderCoefficient (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    ℝ × AddCircle (2 * Real.pi) → ℝ :=
  fun p => radialCircleCoefficient φ c hper p.1 p.2

/-- Smoothness on the real cover and genuine periodic descent give a
continuous coefficient on the topological radius-times-angle cylinder. -/
theorem continuous_radialCylinderCoefficient (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    Continuous (radialCylinderCoefficient φ c hper) := by
  rw [← (IsOpenQuotientMap.id.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  change Continuous (fun p : ℝ × ℝ => radialCoefficient φ c p)
  exact (smooth_radialCoefficient φ c hφ).continuous

theorem radialCircleCoefficient_pos {φ : ℝ × ℝ → ℝ} {c ρ : ℝ}
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρR : ρ < outerRadius c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    (θ : AddCircle (2 * Real.pi)) :
    0 < radialCircleCoefficient φ c hper ρ θ := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [radialCircleCoefficient_coe]
    exact radialCoefficient_pos hc hρ0 hρR (fun u hu => hφ u hu t)

theorem radialCircleCoefficient_flat (φ : ℝ × ℝ → ℝ) (c ρ : ℝ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (hρ : 0 ≤ ρ ∧ ρ ≤ c) (θ : AddCircle (2 * Real.pi)) :
    radialCircleCoefficient φ c hper ρ θ = ρ := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [radialCircleCoefficient_coe]
    exact radialCoefficient_flat φ c ρ t hρ

/-- The full cap's local warped metric is strictly positive at every
nonzero coordinate tangent vector away from the polar center. -/
theorem radialMetricQuadratic_pos {φ : ℝ × ℝ → ℝ} {c ρ : ℝ}
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρR : ρ < outerRadius c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    (θ : AddCircle (2 * Real.pi)) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    0 < v.1 ^ 2 +
      (radialCircleCoefficient φ c hper ρ θ * v.2) ^ 2 := by
  have hcoeff := radialCircleCoefficient_pos hper hc hρ0 hρR hφ θ
  by_cases ha : v.1 = 0
  · have hb : v.2 ≠ 0 := by
      intro hz
      exact hv (Prod.ext ha hz)
    have hmul : radialCircleCoefficient φ c hper ρ θ * v.2 ≠ 0 :=
      mul_ne_zero hcoeff.ne' hb
    have hs : 0 < (radialCircleCoefficient φ c hper ρ θ * v.2) ^ 2 :=
      sq_pos_of_ne_zero hmul
    nlinarith
  · have hs : 0 < v.1 ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg (radialCircleCoefficient φ c hper ρ θ * v.2)]

end SteklovLean.FlatCapFullWarping

/-- info: 'SteklovLean.FlatCapFullWarping.smooth_radialCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFullWarping.smooth_radialCoefficient

/-- info: 'SteklovLean.FlatCapFullWarping.continuous_radialCylinderCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFullWarping.continuous_radialCylinderCoefficient

/-- info: 'SteklovLean.FlatCapFullWarping.radialMetricQuadratic_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFullWarping.radialMetricQuadratic_pos
