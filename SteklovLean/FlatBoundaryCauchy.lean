module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

open Complex Filter InnerProductSpace Metric Set

namespace SteklovLean.FlatBoundaryCauchy

/-- A function which vanishes on a real interval has zero tangential derivative there. -/
lemma fderiv_one_eq_zero_of_eq_zero_on_real_interval
    {u : ℂ → ℝ} {r : ℝ} (hu : DifferentiableOn ℝ u (ball 0 r))
    (hzero : ∀ x : ℝ, x ∈ Set.Ioo (-r) r → u (x : ℂ) = 0) :
    ∀ x : ℝ, x ∈ Set.Ioo (-r) r → fderiv ℝ u (x : ℂ) 1 = 0 := by
  intro x hx
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  have hlocal : (fun y : ℝ ↦ u (y : ℂ)) =ᶠ[nhds x] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hzero y hy
  have hrestricted : HasDerivAt (fun y : ℝ ↦ u (y : ℂ)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hlocal
  have hcomp : HasFDerivAt (fun y : ℝ ↦ u (y : ℂ))
      ((fderiv ℝ u (x : ℂ)).comp Complex.ofRealCLM) x :=
    (hu.differentiableAt (isOpen_ball.mem_nhds hxr)).hasFDerivAt.comp x
      Complex.ofRealCLM.hasFDerivAt
  have hrestricted' : HasDerivAt (fun y : ℝ ↦ u (y : ℂ))
      (fderiv ℝ u (x : ℂ) 1) x := by
    simpa using hcomp.hasDerivAt
  exact hrestricted'.unique hrestricted

/-- Flat interior Cauchy uniqueness on a disk.  If a harmonic function on a full disk has zero
Dirichlet and normal data on a nontrivial real interval through the center, then it vanishes on
the disk.  This is the analytic endpoint needed after a separate honest reflection theorem. -/
theorem eqOn_zero_ball_of_harmonic_of_zero_cauchy_on_real_interval
    {u : ℂ → ℝ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hu : HarmonicOnNhd u (ball 0 R))
    (hdir : ∀ x : ℝ, x ∈ Set.Ioo (-r) r → u (x : ℂ) = 0)
    (hnormal : ∀ x : ℝ, x ∈ Set.Ioo (-r) r →
      fderiv ℝ u (x : ℂ) I = 0) :
    Set.EqOn u 0 (ball 0 R) := by
  have hR : 0 < R := lt_trans hr hrR
  have hudiff : DifferentiableOn ℝ u (ball 0 R) := fun z hz ↦
    ((hu z hz).1.differentiableAt (by norm_num)).differentiableWithinAt
  have htangent : ∀ x : ℝ, x ∈ Set.Ioo (-r) r →
      fderiv ℝ u (x : ℂ) 1 = 0 := by
    intro x hx
    exact fderiv_one_eq_zero_of_eq_zero_on_real_interval
      (hudiff.mono (ball_subset_ball hrR.le)) hdir x hx
  let g : ℂ → ℂ := fun z ↦
    fderiv ℝ u z 1 - I * fderiv ℝ u z I
  have hg : AnalyticOnNhd ℂ g (ball 0 R) := fun z hz ↦ by
    simpa [g] using HarmonicAt.analyticAt_complex_partial (hu z hz)
  have hgReal : ∀ x : ℝ, x ∈ Set.Ioo (-r) r → g (x : ℂ) = 0 := by
    intro x hx
    simp [g, htangent x hx, hnormal x hx]
  have hclosure : (0 : ℂ) ∈ closure ({z : ℂ | g z = 0} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a : ℝ := min (r / 2) (ε / 2)
    have ha : 0 < a := by
      exact lt_min (half_pos hr) (half_pos hε)
    have har : a < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have haε : a < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨(a : ℂ), ?_, ?_⟩
    · constructor
      · exact hgReal a (by constructor <;> linarith)
      · simpa using ha.ne'
    · simpa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using haε
  have hgzero : Set.EqOn g 0 (ball 0 R) :=
    hg.eqOn_zero_of_preconnected_of_mem_closure
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hclosure
  have hfderivZero : Set.EqOn (fderiv ℝ u) 0 (ball 0 R) := by
    intro z hz
    have hgz := hgzero hz
    have hOne : fderiv ℝ u z 1 = 0 := by
      have hre := congrArg Complex.re hgz
      simpa [g] using hre
    have hI : fderiv ℝ u z I = 0 := by
      have him := congrArg Complex.im hgz
      simpa [g] using him
    apply ContinuousLinearMap.ext
    intro v
    nth_rw 1 [(by simp : v = v.re • (1 : ℂ) + v.im • I)]
    rw [map_add, map_smul, map_smul, hOne, hI, smul_zero, smul_zero, add_zero]
    rfl
  intro z hz
  calc
    u z = u 0 := isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hudiff hfderivZero hz (mem_ball_self hR)
    _ = 0 := hdir 0 (by constructor <;> linarith)

end SteklovLean.FlatBoundaryCauchy

section AxiomCheck

/-- info: 'SteklovLean.FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval

/-- info: 'SteklovLean.FlatBoundaryCauchy.eqOn_zero_ball_of_harmonic_of_zero_cauchy_on_real_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatBoundaryCauchy.eqOn_zero_ball_of_harmonic_of_zero_cauchy_on_real_interval

end AxiomCheck
