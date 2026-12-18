module

public import SteklovLean.ConformalFermiFiniteCollarCInfinity
public import SteklovLean.FlatCapSmoothRiemannianMetric

@[expose] public section

/-!
# A smooth flat-centre cap from supplied finite-collar data

The new coherent C-infinity extension is fed into the existing flat-cap
interpolation. This yields one cap warping coefficient with exact old-side
agreement, global angular periodicity, positivity on the punctured cap,
and the Euclidean polar formula near the centre.
-/

noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Topology Manifold

namespace SteklovLean.ConformalFermiSmoothCapBridge

open ProductHalfPlaneC1Splice
open ConformalFermiFiniteCollarCInfinity
open FlatCapSmoothRiemannianMetric

/-- The actual smooth cap interpolation applied to one coherent extension
of a supplied positive finite Fermi collar. -/
theorem exists_smooth_flat_cap_coefficient
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε) (a c : ℝ) (hc : 0 < c)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η,
      φ (v, η + 2 * Real.pi) = φ (v, η)) :
    ∃ χ : Plane → ℝ,
      ContDiff ℝ ∞ χ ∧
      EqOn χ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ : ℝ, 0 ≤ u → u < 3 + c → 0 < χ (u, θ)) ∧
      (∀ θ ρ : ℝ, 0 ≤ ρ → ρ ≤ c → χ (3 + c - ρ, θ) = ρ) ∧
      (∀ u θ : ℝ, χ (u, θ + 2 * Real.pi) = χ (u, θ)) := by
  obtain ⟨Φ, hΦsmooth, hΦpos, hΦold, hΦper⟩ :=
    exists_positive_periodic_extension_infty hε (by positivity : 0 < 2 * Real.pi)
      a hφ hpos hper
  refine ⟨SmoothFlatCapCoefficient.coefficient Φ c,
    SmoothFlatCapCoefficient.smooth Φ c hΦsmooth, ?_, ?_, ?_, ?_⟩
  · intro p hp
    cases p with
    | mk u θ =>
        rw [SmoothFlatCapCoefficient.old_side Φ c u θ hp.1.2]
        exact hΦold hp
  · intro u θ hu hu1
    exact SmoothFlatCapCoefficient.positive hc hu hu1
      (fun v _ => hΦpos (v, θ))
  · intro θ ρ hρ hρc
    exact SmoothFlatCapCoefficient.polar_exact Φ c θ ρ ⟨hρ, hρc⟩
  · intro u θ
    exact SmoothFlatCapCoefficient.periodic Φ c (2 * Real.pi) u θ
      (hΦper u θ)

/-- The same finite-collar input supplies a genuine smooth Riemannian
metric on the entire open flat-centre cap. The metric is the existing
Cartesian tensor, applied to the newly constructed one C∞ coefficient. -/
theorem exists_smooth_cap_metric_from_finite_collar
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε) (a c : ℝ) (hc : 0 < c)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η,
      φ (v, η + 2 * Real.pi) = φ (v, η)) :
    ∃ (Φ : Plane → ℝ) (hΦsmooth : ContDiff ℝ ∞ Φ)
        (hΦper : ∀ u θ, Φ (u, θ + 2 * Real.pi) = Φ (u, θ))
        (hΦpos : ∀ p, 0 < Φ p),
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (letI : ChartedSpace FlatCapCartesianTensor.Plane (Disk c) := diskChartedSpace c hc
       letI : IsManifold 𝓘(ℝ, FlatCapCartesianTensor.Plane) ∞ (Disk c) :=
         diskIsManifold c hc
       ∀ p : Disk c,
         (capMetric Φ c hc hΦsmooth hΦper
           (fun u _ θ => hΦpos (u, θ))).inner p =
           FlatCapCartesianTensor.metricInner Φ c p.1) := by
  obtain ⟨Φ, hΦsmooth, hΦpos, hΦold, hΦper⟩ :=
    exists_positive_periodic_extension_infty hε (by positivity : 0 < 2 * Real.pi)
      a hφ hpos hper
  refine ⟨Φ, hΦsmooth, hΦper, hΦpos, hΦold, ?_⟩
  intro p
  rfl

end SteklovLean.ConformalFermiSmoothCapBridge

/-- info: 'SteklovLean.ConformalFermiSmoothCapBridge.exists_smooth_flat_cap_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiSmoothCapBridge.exists_smooth_flat_cap_coefficient

/-- info: 'SteklovLean.ConformalFermiSmoothCapBridge.exists_smooth_cap_metric_from_finite_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiSmoothCapBridge.exists_smooth_cap_metric_from_finite_collar
