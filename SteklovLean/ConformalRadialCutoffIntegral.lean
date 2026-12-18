module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ConformalEndCutoffCoordinateFlux
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Exact integral of the conformal-end radial cutoff derivative

The compact-core cutoff reads as a smooth radial function on every puncture
chart. Along `z=exp(-t)` it equals one at the outer edge of the chart and
eventually equals zero down the end. Its derivative has compact support in the
finite transition interval, so the improper FTC gives integral exactly `-1`.
-/

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section
set_option autoImplicit false

namespace SteklovLean.ConformalRadialCutoffIntegral

open SteklovLean.ConformalArticleAsymptoticExtraction
open SteklovLean.ConformalCompactCoreCutoff
open SteklovLean.ConformalEndCutoffCoordinateFlux
open SteklovLean.FinitePunctureStandingGeometry
open SteklovLean.HuberOssermanBridge

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The one-dimensional cutoff profile on the logarithmic cylinder. -/
def radialCutoff {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t : ℝ) : ℝ :=
  cutoffReading G l (cylinderPunctureCoord t 0)

theorem contDiff_radialCutoff
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) : ContDiff ℝ ∞ (radialCutoff G l) := by
  have hcoord : (fun t : ℝ => cylinderPunctureCoord t 0) =
      fun t : ℝ => Complex.exp (-(t : ℂ)) := by
    funext t
    simp [cylinderPunctureCoord]
  rw [show radialCutoff G l =
      cutoffReading G l ∘ fun t : ℝ => cylinderPunctureCoord t 0 by rfl,
    hcoord]
  exact (contDiff_cutoffReading G l).comp
    (Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff.neg)

theorem outerRadius_pos
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) : 0 < outerRadius G.standing l :=
  (G.standing.truncationRadius_pos l).trans
    (truncationRadius_lt_outerRadius G.standing l)

theorem transition_start_lt_end
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    -Real.log (outerRadius G.standing l) <
      -Real.log (G.standing.truncationRadius l) := by
  have hlog := Real.log_lt_log (G.standing.truncationRadius_pos l)
    (truncationRadius_lt_outerRadius G.standing l)
  linarith

theorem radialCutoff_eq_one_of_lt_transition
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {t : ℝ}
    (ht : t < -Real.log (outerRadius G.standing l)) :
    radialCutoff G l t = 1 := by
  have hr : outerRadius G.standing l < Real.exp (-t) := by
    rw [← Real.exp_log (outerRadius_pos G l)]
    exact Real.exp_lt_exp.mpr (by linarith)
  unfold radialCutoff cutoffReading
  rw [endBump_zero_of_outerRadius_le_norm G.standing l]
  · norm_num
  · simpa only [norm_cylinderPunctureCoord] using hr.le

theorem radialCutoff_eq_zero_of_transition_lt
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {t : ℝ}
    (ht : -Real.log (G.standing.truncationRadius l) < t) :
    radialCutoff G l t = 0 := by
  have hr : Real.exp (-t) < G.standing.truncationRadius l := by
    rw [← Real.exp_log (G.standing.truncationRadius_pos l)]
    exact Real.exp_lt_exp.mpr (by linarith)
  unfold radialCutoff cutoffReading
  rw [endBump_one_of_mem_closedBall G.standing l]
  · norm_num
  · rw [mem_closedBall, dist_zero_right, norm_cylinderPunctureCoord]
    exact hr.le

theorem deriv_radialCutoff_eq_zero_of_lt_transition
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {t : ℝ}
    (ht : t < -Real.log (outerRadius G.standing l)) :
    deriv (radialCutoff G l) t = 0 := by
  have hev : radialCutoff G l =ᶠ[𝓝 t] fun _ : ℝ ↦ 1 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact radialCutoff_eq_one_of_lt_transition G l hs
  rw [hev.deriv_eq]
  simp

theorem deriv_radialCutoff_eq_zero_of_transition_lt
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {t : ℝ}
    (ht : -Real.log (G.standing.truncationRadius l) < t) :
    deriv (radialCutoff G l) t = 0 := by
  have hev : radialCutoff G l =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact radialCutoff_eq_zero_of_transition_lt G l hs
  rw [hev.deriv_eq]
  simp

/-- The derivative is supported inside the finite transition interval. -/
theorem hasCompactSupport_deriv_radialCutoff
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    HasCompactSupport (deriv (radialCutoff G l)) := by
  let A := -Real.log (outerRadius G.standing l)
  let B := -Real.log (G.standing.truncationRadius l)
  refine HasCompactSupport.intro (K := Set.Icc A B) isCompact_Icc ?_
  intro t ht
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · have hev : radialCutoff G l =ᶠ[𝓝 t] fun _ : ℝ ↦ 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact radialCutoff_eq_one_of_lt_transition G l hs
    rw [hev.deriv_eq]
    simp
  · have hev : radialCutoff G l =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact radialCutoff_eq_zero_of_transition_lt G l hs
    rw [hev.deriv_eq]
    simp

theorem integrable_deriv_radialCutoff
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    Integrable (deriv (radialCutoff G l)) := by
  exact ((contDiff_radialCutoff G l).of_le (by norm_num)).continuous_deriv le_rfl
    |>.integrable_of_hasCompactSupport (hasCompactSupport_deriv_radialCutoff G l)

theorem tendsto_radialCutoff_atTop
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    Tendsto (radialCutoff G l) atTop (𝓝 0) := by
  have hev : radialCutoff G l =ᶠ[atTop] fun _ : ℝ => 0 := by
    filter_upwards [Ioi_mem_atTop
      (-Real.log (G.standing.truncationRadius l))] with t ht
    exact radialCutoff_eq_zero_of_transition_lt G l ht
  exact hev.tendsto

theorem radialCutoff_at_chartStart
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    radialCutoff G l (-Real.log (R l)) = 1 := by
  have houter : outerRadius G.standing l ≤ R l :=
    (outerRadius_lt_radius G.standing l).le
  unfold radialCutoff cutoffReading
  rw [endBump_zero_of_outerRadius_le_norm G.standing l]
  · norm_num
  · rw [norm_cylinderPunctureCoord, neg_neg,
      Real.exp_log (G.standing.radius_pos l)]
    exact houter

/-- Exact endpoint evaluation of the radial cutoff derivative on the whole
open logarithmic half-line of the puncture chart. -/
theorem integral_Ioi_deriv_radialCutoff
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    ∫ t in Set.Ioi (-Real.log (R l)), deriv (radialCutoff G l) t = -1 := by
  have hderiv : ∀ t ∈ Set.Ici (-Real.log (R l)),
      HasDerivAt (radialCutoff G l) (deriv (radialCutoff G l) t) t := by
    intro t _
    exact ((contDiff_radialCutoff G l).differentiable (by simp) t).hasDerivAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_deriv_radialCutoff G l).integrableOn
    (tendsto_radialCutoff_atTop G l), radialCutoff_at_chartStart]
  norm_num

end SteklovLean.ConformalRadialCutoffIntegral

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalRadialCutoffIntegral.integral_Ioi_deriv_radialCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRadialCutoffIntegral.integral_Ioi_deriv_radialCutoff
