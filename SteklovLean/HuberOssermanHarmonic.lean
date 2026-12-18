module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Instances.AddCircle.Real
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.HuberOssermanConformal
public import SteklovLean.HuberOssermanMeromorphic

@[expose] public section

open MeasureTheory

/-!
# Analytic harmonic transfer on the flat puncture model

This module proves the analytic consumer available after a punctured-disk chart has been supplied:
the real part of an analytic field remains harmonic after composition with `exp (-w)`.  The tail
version below uses the actual punctured-disk target and the strict cylinder half-plane condition.
It does not prove Huber uniformization, Osserman's theorem, geometric conformality, or any
identification of this model with a regular end.
-/

noncomputable section

open scoped Topology InnerProductSpace ComplexConjugate
open InnerProductSpace
open Laplacian

namespace SteklovLean.HuberOssermanHarmonic

open SteklovLean.HuberOssermanBridge
open SteklovLean.HuberOssermanConformal

/-- The real-valued field obtained by pulling an analytic complex field through `exp (-w)`. -/
def cylinderRealPartPullback (F : ℂ → ℂ) : ℂ → ℝ :=
  fun w ↦ (F (punctureExp w)).re

/-- The exponential puncture map is analytic everywhere on the complex cylinder cover. -/
theorem analyticAt_punctureExp (w : ℂ) : AnalyticAt ℂ punctureExp w := by
  unfold punctureExp
  fun_prop

/-- The puncture map has the expected modulus on the complex cylinder cover. -/
theorem norm_punctureExp (w : ℂ) : ‖punctureExp w‖ = Real.exp (-w.re) := by
  simp [punctureExp, Complex.norm_exp]

/-- The puncture map never reaches the puncture on the complex cylinder cover. -/
theorem punctureExp_ne_zero (w : ℂ) : punctureExp w ≠ 0 :=
  Complex.exp_ne_zero _

/-- The analytic pullback respects the complex deck shift of the puncture cover. -/
theorem cylinderRealPartPullback_add_two_pi_mul_I
    (F : ℂ → ℂ) (w : ℂ) :
    cylinderRealPartPullback F (w + 2 * Real.pi * Complex.I) =
      cylinderRealPartPullback F w := by
  simp [cylinderRealPartPullback, punctureExp_add_two_pi_mul_I]

/-- The pulled-back real field is periodic on the complex cylinder cover. -/
theorem periodic_cylinderRealPartPullback (F : ℂ → ℂ) :
    Function.Periodic (cylinderRealPartPullback F) (2 * Real.pi * Complex.I) := by
  intro w
  exact cylinderRealPartPullback_add_two_pi_mul_I F w

/-- The pulled-back field at fixed real height is periodic in the real angular lift. -/
theorem periodic_cylinderRealPartPullback_angle (F : ℂ → ℂ) (t : ℝ) :
    Function.Periodic
      (fun θ : ℝ ↦ cylinderRealPartPullback F ((t : ℂ) + Complex.I * (θ : ℂ)))
      (2 * Real.pi) := by
  intro θ
  have hdeck := cylinderRealPartPullback_add_two_pi_mul_I F
    ((t : ℂ) + Complex.I * (θ : ℂ))
  change cylinderRealPartPullback F
      ((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
    cylinderRealPartPullback F ((t : ℂ) + Complex.I * (θ : ℂ))
  rw [show (t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      ((t : ℂ) + Complex.I * (θ : ℂ)) + 2 * Real.pi * Complex.I by
    push_cast
    ring]
  exact hdeck

/-- The analytic tail field descends to the actual angular quotient at each fixed height.  This
is only a quotient-field definition; no harmonicity on `AddCircle` is asserted here. -/
noncomputable def cylinderRealPartPullbackCircle (F : ℂ → ℂ) (t : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (periodic_cylinderRealPartPullback_angle F t).lift

/-- The quotient field agrees with its real angular lift. -/
theorem cylinderRealPartPullbackCircle_coe (F : ℂ → ℂ) (t θ : ℝ) :
    cylinderRealPartPullbackCircle F t (θ : AddCircle (2 * Real.pi)) =
      cylinderRealPartPullback F ((t : ℂ) + Complex.I * (θ : ℂ)) :=
  (periodic_cylinderRealPartPullback_angle F t).lift_coe θ

/-- Tail analyticity gives continuity of the descended field at every fixed height in the tail.
This is a regularity statement for the quotient carrier only; it does not assert quotient
harmonicity or identify the carrier with a geometric end. -/
theorem continuous_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail
    (t₀ t : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (ht : t₀ < t) :
    Continuous (cylinderRealPartPullbackCircle F t) := by
  have hcont : Continuous
      (fun θ : ℝ ↦ cylinderRealPartPullback F ((t : ℂ) + Complex.I * (θ : ℂ))) := by
    apply continuous_iff_continuousAt.2
    intro θ
    have htail : punctureExp ((t : ℂ) + Complex.I * (θ : ℂ)) ∈
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
      refine ⟨punctureExp_ne_zero _, ?_⟩
      rw [norm_punctureExp]
      simpa using (Real.exp_lt_exp.mpr (neg_lt_neg ht))
    have hz : ContinuousAt
        (fun θ : ℝ ↦ (t : ℂ) + Complex.I * (θ : ℂ)) θ := by fun_prop
    have hFz : ContinuousAt F (punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))) :=
      (hF _ htail).continuousAt
    have hinner : ContinuousAt
        (fun θ : ℝ ↦ punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))) θ :=
      ContinuousAt.comp' (f := fun θ : ℝ ↦
        (t : ℂ) + Complex.I * (θ : ℂ)) (g := punctureExp) (x := θ)
        (analyticAt_punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))).continuousAt hz
    have hcomp : ContinuousAt
        (fun θ : ℝ ↦ F (punctureExp ((t : ℂ) + Complex.I * (θ : ℂ)))) θ := by
      exact ContinuousAt.comp' (f := fun θ : ℝ ↦
        punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))) (g := F) (x := θ) hFz hinner
    exact Complex.continuous_re.continuousAt.comp' hcomp
  unfold cylinderRealPartPullbackCircle Function.Periodic.lift
  exact hcont.quotient_liftOn' _

/-- Tail analyticity gives joint continuity of the pulled-back field on the strict cylinder
half-plane.  This is a cover-level regularity statement and does not identify the half-plane
with a geometric end. -/
theorem continuousOn_cylinderRealPartPullback_of_analyticOnNhd_tail
    (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    ContinuousOn (cylinderRealPartPullback F) {w : ℂ | t₀ < w.re} := by
  intro w hw
  have htail : punctureExp w ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    refine ⟨punctureExp_ne_zero w, ?_⟩
    rw [norm_punctureExp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hw)
  have hFz : ContinuousAt F (punctureExp w) := (hF _ htail).continuousAt
  have hinner : ContinuousAt punctureExp w := (analyticAt_punctureExp w).continuousAt
  have hcomp : ContinuousAt (fun z ↦ F (punctureExp z)) w :=
    ContinuousAt.comp' (f := punctureExp) (g := F) (x := w) hFz hinner
  exact Complex.continuous_re.continuousAt.comp' hcomp |>.continuousWithinAt

/-- A supplied puncture-side power bound becomes the corresponding exponential cylinder bound.
This is an explicit analytic growth transfer only; the bound is not inferred from the paper's
weighted space or from a geometric regular-end hypothesis. -/
theorem abs_cylinderRealPartPullback_le_of_norm_target_le_rpow
    (t₀ κ C : ℝ) {F : ℂ → ℂ}
    (hgrowth : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ < Real.exp (-t₀) →
      ‖F z‖ ≤ C * ‖z‖ ^ (-κ)) :
    ∀ {w : ℂ}, t₀ < w.re →
      |cylinderRealPartPullback F w| ≤ C * Real.exp (κ * w.re) := by
  intro w hw
  have htail : punctureExp w ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    refine ⟨punctureExp_ne_zero w, ?_⟩
    rw [norm_punctureExp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hw)
  unfold cylinderRealPartPullback
  calc
    |(F (punctureExp w)).re| ≤ ‖F (punctureExp w)‖ := Complex.abs_re_le_norm _
    _ ≤ C * ‖punctureExp w‖ ^ (-κ) := hgrowth htail.1 htail.2
    _ = C * Real.exp (κ * w.re) := by
      rw [norm_punctureExp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 2
      ring

/-- The conditional meromorphic simple-pole normal form is available directly at the named
`cylinderRealPartPullback` carrier.  This is only a cross-module analytic consumer: the
meromorphicity, pole order, and conjugate branch remain supplied hypotheses, and no geometric
end is inferred. -/
theorem exists_cylinderRealPartPullback_le_of_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t : ℝ in Filter.atTop, ∀ θ : ℝ,
        |cylinderRealPartPullback
            (fun z : ℂ ↦ f z + conj (g z))
            ((t : ℂ) + Complex.I * (θ : ℂ))| ≤ C * Real.exp t := by
  obtain ⟨C, hC, hbound⟩ :=
    HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_le_of_onePole_plus_conj_normalForm
      hf horder hg hg_zero
  refine ⟨C, hC, ?_⟩
  simpa only [cylinderRealPartPullback, Function.comp_apply, punctureExp,
    cylinderPunctureCoord] using hbound

/-- The descended tail field is jointly continuous after restricting the longitudinal coordinate
to a strict half-line.  The proof uses the quotient map in the angular variable; it is still a
flat carrier statement and does not identify this product with a geometric end. -/
noncomputable def cylinderRealPartPullbackCircleUncurried_Ioi
    (F : ℂ → ℂ) (t₀ : ℝ) : Set.Ioi t₀ × AddCircle (2 * Real.pi) → ℝ :=
  fun p ↦ cylinderRealPartPullbackCircle F p.1.1 p.2

theorem continuous_cylinderRealPartPullbackCircleUncurried_Ioi_of_analyticOnNhd_tail
    (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    Continuous (cylinderRealPartPullbackCircleUncurried_Ioi F t₀) := by
  letI : LocallyCompactSpace (Set.Ioi t₀) := isOpen_Ioi.locallyCompactSpace
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : Set.Ioi t₀ × ℝ ↦
    cylinderRealPartPullback F ((p.1.1 : ℂ) + Complex.I * (p.2 : ℂ)))
  apply continuous_iff_continuousAt.2
  intro p
  have htail : punctureExp ((p.1.1 : ℂ) + Complex.I * (p.2 : ℂ)) ∈
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    refine ⟨punctureExp_ne_zero _, ?_⟩
    rw [norm_punctureExp]
    have hre : ((p.1.1 : ℂ) + Complex.I * (p.2 : ℂ)).re = (p.1.1 : ℝ) := by
      simp
    rw [hre]
    exact Real.exp_lt_exp.mpr (neg_lt_neg p.1.2)
  have hFz : ContinuousAt F
      (punctureExp ((p.1.1 : ℂ) + Complex.I * (p.2 : ℂ))) :=
    (hF _ htail).continuousAt
  have hz : ContinuousAt
      (fun q : Set.Ioi t₀ × ℝ ↦ (q.1.1 : ℂ) + Complex.I * (q.2 : ℂ)) p := by
    fun_prop
  have hinner : ContinuousAt
      (fun q : Set.Ioi t₀ × ℝ ↦ punctureExp
        ((q.1.1 : ℂ) + Complex.I * (q.2 : ℂ))) p :=
    ContinuousAt.comp' (f := fun q : Set.Ioi t₀ × ℝ ↦
      (q.1.1 : ℂ) + Complex.I * (q.2 : ℂ)) (g := punctureExp) (x := p)
      (analyticAt_punctureExp ((p.1.1 : ℂ) + Complex.I * (p.2 : ℂ))).continuousAt hz
  exact Complex.continuous_re.continuousAt.comp'
    (ContinuousAt.comp' (f := fun q : Set.Ioi t₀ × ℝ ↦ punctureExp
      ((q.1.1 : ℂ) + Complex.I * (q.2 : ℂ))) (g := F) (x := p) hFz hinner)

/-- The continuous descended tail slice is an actual Haar-`L²` function on the angular circle.
This is only compact-circle integrability and does not provide a weighted cylinder or geometric
surface Sobolev statement. -/
theorem memLp_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail
    (t₀ t : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (ht : t₀ < t) :
    MemLp (cylinderRealPartPullbackCircle F t) 2
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩) := by
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  let g : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨cylinderRealPartPullbackCircle F t,
      continuous_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail t₀ t hF ht⟩
  change MemLp (g : AddCircle (2 * Real.pi) → ℝ) 2 AddCircle.haarAddCircle
  exact ContinuousMap.memLp AddCircle.haarAddCircle ℝ g

/-- An analytic field on the target gives a harmonic real part after the puncture pullback. -/
theorem harmonicAt_cylinderRealPartPullback
    {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F (punctureExp w)) :
    HarmonicAt (cylinderRealPartPullback F) w := by
  unfold cylinderRealPartPullback
  simpa only [Function.comp_apply] using
    (hF.comp (analyticAt_punctureExp w)).harmonicAt_re

/-- Two analytic branches on the punctured-disk tail give a harmonic real field after the flat
puncture pullback, including the conjugate-holomorphic branch used by the conditional Osserman
normal form.  This is a flat analytic consumer only; it does not construct either branch from a
geometric end or identify the cylinder with that end. -/
theorem harmonicOnNhd_twoBranchCylinderPullback_of_analyticOnNhd_tail
    (t₀ : ℝ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    HarmonicOnNhd
      (fun w : ℂ ↦ (f (punctureExp w) + conj (g (punctureExp w))).re)
      {w : ℂ | t₀ < w.re} := by
  intro w hw
  have htail : punctureExp w ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    refine ⟨punctureExp_ne_zero w, ?_⟩
    rw [norm_punctureExp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hw)
  have hfcomp : AnalyticAt ℂ (fun z : ℂ ↦ f (punctureExp z)) w :=
    (hf _ htail).comp (analyticAt_punctureExp w)
  have hgcomp : AnalyticAt ℂ (fun z : ℂ ↦ g (punctureExp z)) w :=
    (hg _ htail).comp (analyticAt_punctureExp w)
  have hstar : (star (fun z : ℂ ↦ g (punctureExp z))) =
      (fun z : ℂ ↦ conj (g (punctureExp z))) := by
    funext z
    rfl
  have hconj := hgcomp.harmonicAt_conj
  change HarmonicAt (star (fun z : ℂ ↦ g (punctureExp z))) w at hconj
  rw [hstar] at hconj
  have hconj_re := hconj.comp_CLM Complex.reCLM
  have hsum := hfcomp.harmonicAt_re.add hconj_re
  have hcomp :
      (fun z : ℂ ↦ (f (punctureExp z)).re) +
          Complex.reCLM ∘ (fun z : ℂ ↦ conj (g (punctureExp z))) =
        (fun z : ℂ ↦ (f (punctureExp z)).re) +
          (fun z : ℂ ↦ (conj (g (punctureExp z))).re) := by
    funext z
    simp [Function.comp_apply]
  rw [hcomp] at hsum
  have hfun :
      (fun z : ℂ ↦ (f (punctureExp z)).re) +
          (fun z : ℂ ↦ (conj (g (punctureExp z))).re) =
        (fun z : ℂ ↦ (f (punctureExp z) + conj (g (punctureExp z))).re) := by
    funext z
    simp
  rw [hfun] at hsum
  exact hsum

/-- A positive displayed conformal factor annihilates the two-branch pulled-back field on the
strict tail.  The operator here is the explicit coordinate expression from
`HuberOssermanConformal`; no geometric Laplace--Beltrami identification is asserted. -/
theorem conformalComplexLaplacian_eq_zero_of_twoBranchCylinderPullback_of_analyticOnNhd_tail
    (lambda : ℂ → ℝ) (t₀ : ℝ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (hlambda : ∀ w, 0 < lambda w) {w : ℂ} (hw : t₀ < w.re) :
    conformalComplexLaplacian lambda
      (fun z : ℂ ↦ (f (punctureExp z) + conj (g (punctureExp z))).re) w = 0 := by
  exact conformalComplexLaplacian_eq_zero_of_harmonicAt lambda _ w (hlambda w)
    (harmonicOnNhd_twoBranchCylinderPullback_of_analyticOnNhd_tail
      t₀ hf hg w hw)

/-- A meromorphic branch at the puncture and an analytic branch at the puncture are jointly
harmonic after the flat pullback on some strict cylinder tail.  The threshold is extracted from
Mathlib's local analyticity facts, so no global meromorphicity or geometric end is being assumed.
This remains a flat complex-analysis reduction, not the Huber--Osserman theorem. -/
theorem exists_harmonicOnNhd_twoBranchCylinderPullback_of_meromorphicAt
    {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ t₀ : ℝ,
      HarmonicOnNhd
        (fun w : ℂ ↦ (f (punctureExp w) + conj (g (punctureExp w))).re)
        {w : ℂ | t₀ < w.re} := by
  have hfa : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → AnalyticAt ℂ f z :=
    eventually_nhdsWithin_iff.mp hf.eventually_analyticAt
  obtain ⟨εf, hεf, hballf⟩ := Metric.eventually_nhds_iff.mp hfa
  obtain ⟨εg, hεg, hgb⟩ := hg.exists_ball_analyticOnNhd
  have hft : ∀ᶠ t in Filter.atTop, Real.exp (-t) < εf :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hεf)
  have hgt : ∀ᶠ t in Filter.atTop, Real.exp (-t) < εg :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hεg)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hft.and hgt)
  have hft₀ : Real.exp (-t₀) < εf := (ht₀ t₀ le_rfl).1
  have hgt₀ : Real.exp (-t₀) < εg := (ht₀ t₀ le_rfl).2
  have hfTail : AnalyticOnNhd ℂ f
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro z hz
    exact hballf (by
      calc
        dist z 0 = ‖z‖ := by simp
        _ < Real.exp (-t₀) := hz.2
        _ < εf := hft₀) hz.1
  have hgTail : AnalyticOnNhd ℂ g
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro z hz
    apply hgb
    rw [Metric.mem_ball]
    calc
      dist z 0 = ‖z‖ := by simp
      _ < Real.exp (-t₀) := hz.2
      _ < εg := hgt₀
  exact ⟨t₀, harmonicOnNhd_twoBranchCylinderPullback_of_analyticOnNhd_tail
    t₀ hfTail hgTail⟩

/-- A positive displayed conformal factor consumes the preceding meromorphic/analytic tail
reduction.  This remains a conditional flat-cylinder statement: no geometric conformal chart or
Laplace--Beltrami identification is supplied. -/
theorem exists_conformalComplexLaplacian_eq_zero_of_meromorphicAt
    (lambda : ℂ → ℝ) {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : AnalyticAt ℂ g 0)
    (hlambda : ∀ w, 0 < lambda w) :
    ∃ t₀ : ℝ, ∀ {w : ℂ}, t₀ < w.re →
      conformalComplexLaplacian lambda
        (fun z : ℂ ↦ (f (punctureExp z) + conj (g (punctureExp z))).re) w = 0 := by
  obtain ⟨t₀, hharmonic⟩ := exists_harmonicOnNhd_twoBranchCylinderPullback_of_meromorphicAt hf hg
  refine ⟨t₀, ?_⟩
  intro w hw
  exact conformalComplexLaplacian_eq_zero_of_harmonicAt lambda _ w (hlambda w)
    (hharmonic w hw)

/-- Under the standard real-linear identification, the complex pullback is the literal real
coordinate field `(t, theta) |-> Re(F(exp(-(t+i theta))))`. -/
theorem complexPlaneCoordinatePullback_cylinderRealPartPullback_eq
    (F : ℂ → ℂ) (p : ℝ × ℝ) :
    complexPlaneCoordinatePullback (cylinderRealPartPullback F) p =
      (F (cylinderPunctureCoord p.1 p.2)).re := by
  simp only [complexPlaneCoordinatePullback, cylinderRealPartPullback, Function.comp_apply,
    cylinderPunctureCoord, punctureExp, Complex.equivRealProdCLM_symm_apply]
  congr 2
  ring

/-- A globally analytic complex field gives an actual flat-cylinder Laplace equation for its
real-part pullback.  This is the coordinate-side consumer of the harmonic transfer; it does not
construct a geometric end chart or identify a geometric Laplace--Beltrami operator. -/
theorem flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (p : ℝ × ℝ) :
    flatCoordinateLaplacian (complexPlaneCoordinatePullback (cylinderRealPartPullback F)) p = 0 := by
  have hcont : ContDiff ℝ 2 (cylinderRealPartPullback F) :=
    contDiff_iff_contDiffAt.2 fun w ↦
      (harmonicAt_cylinderRealPartPullback (hF (punctureExp w) (by simp))).1
  rw [flatCoordinateLaplacian_complexPlaneCoordinatePullback
    (cylinderRealPartPullback F) hcont p]
  exact (harmonicAt_cylinderRealPartPullback
    (hF (punctureExp (Complex.equivRealProdCLM.symm p)) (by simp))).2.eq_of_nhds

/- The same flat-coordinate conclusion is available at a point whose cylinder coordinate lies
in an analytic punctured-disk tail.  The proof uses an open local representative, so it does not
silently extend tail data to a globally analytic field. -/
theorem flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (p : ℝ × ℝ) (hp : t₀ < (Complex.equivRealProdCLM.symm p).re) :
    flatCoordinateLaplacian (complexPlaneCoordinatePullback (cylinderRealPartPullback F)) p = 0 := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  let u : ℂ → ℝ := cylinderRealPartPullback F
  have hu : HarmonicAt u (L p) :=
    harmonicAt_cylinderRealPartPullback
      (hF (punctureExp (L p)) (by
        refine ⟨punctureExp_ne_zero (L p), ?_⟩
        rw [norm_punctureExp]
        exact Real.exp_lt_exp.mpr (neg_lt_neg hp)))
  obtain ⟨U, hU_nhds, hU⟩ := hu.1.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.1 hU_nhds
  have hV : ContDiffOn ℝ 2 u V := hU.mono hV_sub
  have hLpV : L p ∈ V := hV_mem
  have hpre_open : IsOpen (L ⁻¹' V) := hV_open.preimage L.continuous
  have hp_pre : p ∈ L ⁻¹' V := hLpV
  have hcomp := L.iteratedFDerivWithin_comp_right hV hV_open.uniqueDiffOn
    hpre_open.uniqueDiffOn hp_pre (i := 2) (by norm_num)
  have hcomp' : iteratedFDeriv ℝ 2 (u ∘ L) p =
      (iteratedFDeriv ℝ 2 u (L p)).compContinuousLinearMap fun _ => L := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hpre_open hp_pre,
      ← iteratedFDerivWithin_of_isOpen 2 hV_open hLpV]
    exact hcomp
  have hlong := congrArg (fun h => h ![longitudinalDirection, longitudinalDirection]) hcomp'
  have hang := congrArg (fun h => h ![angularDirection, angularDirection]) hcomp'
  have hlap := congrFun (laplacian_eq_iteratedFDeriv_complexPlane u) (L p)
  have hlong' :
      fderiv ℝ (fderiv ℝ (u ∘ L)) p longitudinalDirection longitudinalDirection =
        ((iteratedFDeriv ℝ 2 u (L p)).compContinuousLinearMap fun _ => L)
          ![longitudinalDirection, longitudinalDirection] := by
    simpa [iteratedFDeriv_two_apply] using hlong
  have hang' :
      fderiv ℝ (fderiv ℝ (u ∘ L)) p angularDirection angularDirection =
        ((iteratedFDeriv ℝ 2 u (L p)).compContinuousLinearMap fun _ => L)
          ![angularDirection, angularDirection] := by
    simpa [iteratedFDeriv_two_apply] using hang
  rw [flatCoordinateLaplacian, complexPlaneCoordinatePullback]
  change fderiv ℝ (fderiv ℝ (u ∘ L)) p longitudinalDirection longitudinalDirection +
      fderiv ℝ (fderiv ℝ (u ∘ L)) p angularDirection angularDirection = 0
  rw [hlong', hang']
  have hlong_vec :
      (fun i : Fin 2 => L (![longitudinalDirection, longitudinalDirection] i)) = ![1, 1] := by
    funext i
    fin_cases i <;> simp [L, longitudinalDirection, Complex.equivRealProdCLM_symm_apply]
  have hang_vec :
      (fun i : Fin 2 => L (![angularDirection, angularDirection] i)) =
        ![Complex.I, Complex.I] := by
    funext i
    fin_cases i <;> simp [L, angularDirection, Complex.equivRealProdCLM_symm_apply]
  calc
    _ = Laplacian.laplacian u (L p) := by
      simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hlong_vec, hang_vec] using hlap.symm
    _ = 0 := hu.2.eq_of_nhds

/- The preceding pointwise flat result feeds the displayed real-coordinate conformal expression
when its scalar factor is supplied positive at that point. -/
theorem conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    (lambda : ℝ × ℝ → ℝ) (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (p : ℝ × ℝ) (hp : t₀ < (Complex.equivRealProdCLM.symm p).re)
    (hlambda : 0 < lambda p) :
    conformalCoordinateLaplacian lambda (complexPlaneCoordinatePullback
      (cylinderRealPartPullback F)) p = 0 := by
  apply (conformalCoordinateLaplacian_eq_zero_iff lambda
    (complexPlaneCoordinatePullback (cylinderRealPartPullback F)) p hlambda).2
  exact flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    t₀ hF p hp

private theorem mem_puncturedDiskTail_of_re_gt
    (t₀ : ℝ) {w : ℂ} (hw : t₀ < w.re) :
    punctureExp w ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  refine ⟨punctureExp_ne_zero w, ?_⟩
  rw [norm_punctureExp]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hw)

/-- Analyticity on the punctured-disk tail is enough for harmonicity on its cylinder half-plane.
This is a genuine domain-restricted consumer; the tail target is not assumed to be a geometric
end or a conformal chart image. -/
theorem harmonicOnNhd_cylinderRealPartPullback_of_analyticOnNhd_tail
    (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    HarmonicOnNhd (cylinderRealPartPullback F) {w : ℂ | t₀ < w.re} := by
  intro w hw
  exact harmonicAt_cylinderRealPartPullback
    (hF (punctureExp w) (mem_puncturedDiskTail_of_re_gt t₀ hw))

/-- The displayed positive conformal coordinate expression annihilates the analytic tail field.
The conclusion is still the flat coordinate expression from `HuberOssermanConformal`; it becomes
geometric only after a separate proof of the induced Laplace--Beltrami formula. -/
theorem conformalComplexLaplacian_eq_zero_of_analyticOnNhd_tail
    (lambda : ℂ → ℝ) (t₀ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)})
    (hlambda : ∀ w, 0 < lambda w) {w : ℂ} (hw : t₀ < w.re) :
    conformalComplexLaplacian lambda (cylinderRealPartPullback F) w = 0 := by
  exact conformalComplexLaplacian_eq_zero_of_harmonicAt lambda
    (cylinderRealPartPullback F) w (hlambda w)
    (harmonicAt_cylinderRealPartPullback
      (hF (punctureExp w) (mem_puncturedDiskTail_of_re_gt t₀ hw)))

/-- A meromorphic/analytic two-branch tail also supplies one strict real-cylinder tail on which
the displayed real-coordinate conformal expression vanishes.  This remains a flat coordinate
consumer: `lambda` is supplied independently and is not identified with an induced geometric
factor. -/
theorem exists_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt
    (lambda : ℝ × ℝ → ℝ) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (hg : AnalyticAt ℂ g 0)
    (hlambda : ∀ p, 0 < lambda p) :
    ∃ t₀ : ℝ, ∀ {p : ℝ × ℝ},
      t₀ < (Complex.equivRealProdCLM.symm p).re →
        conformalCoordinateLaplacian lambda
          (complexPlaneCoordinatePullback (cylinderRealPartPullback f)) p = 0 := by
  have hfa : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → AnalyticAt ℂ f z :=
    eventually_nhdsWithin_iff.mp hf.eventually_analyticAt
  obtain ⟨εf, hεf, hballf⟩ := Metric.eventually_nhds_iff.mp hfa
  obtain ⟨εg, hεg, hgb⟩ := hg.exists_ball_analyticOnNhd
  have hft : ∀ᶠ t in Filter.atTop, Real.exp (-t) < εf :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hεf)
  have hgt : ∀ᶠ t in Filter.atTop, Real.exp (-t) < εg :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hεg)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hft.and hgt)
  have hft₀ : Real.exp (-t₀) < εf := (ht₀ t₀ le_rfl).1
  have hgt₀ : Real.exp (-t₀) < εg := (ht₀ t₀ le_rfl).2
  have hfTail : AnalyticOnNhd ℂ f
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro z hz
    exact hballf (by
      calc
        dist z 0 = ‖z‖ := by simp
        _ < Real.exp (-t₀) := hz.2
        _ < εf := hft₀) hz.1
  have hgTail : AnalyticOnNhd ℂ g
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro z hz
    apply hgb
    rw [Metric.mem_ball]
    calc
      dist z 0 = ‖z‖ := by simp
      _ < Real.exp (-t₀) := hz.2
      _ < εg := hgt₀
  refine ⟨t₀, ?_⟩
  intro p hp
  exact conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail
    lambda t₀ hfTail p hp (hlambda p)

end SteklovLean.HuberOssermanHarmonic

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanHarmonic.analyticAt_punctureExp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.analyticAt_punctureExp

/-- info: 'SteklovLean.HuberOssermanHarmonic.norm_punctureExp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.norm_punctureExp

/-- info: 'SteklovLean.HuberOssermanHarmonic.harmonicAt_cylinderRealPartPullback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.harmonicAt_cylinderRealPartPullback

/-- info: 'SteklovLean.HuberOssermanHarmonic.harmonicOnNhd_twoBranchCylinderPullback_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.harmonicOnNhd_twoBranchCylinderPullback_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.conformalComplexLaplacian_eq_zero_of_twoBranchCylinderPullback_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.conformalComplexLaplacian_eq_zero_of_twoBranchCylinderPullback_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.exists_harmonicOnNhd_twoBranchCylinderPullback_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.exists_harmonicOnNhd_twoBranchCylinderPullback_of_meromorphicAt

/-- info: 'SteklovLean.HuberOssermanHarmonic.exists_conformalComplexLaplacian_eq_zero_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.exists_conformalComplexLaplacian_eq_zero_of_meromorphicAt

/-- info: 'SteklovLean.HuberOssermanHarmonic.cylinderRealPartPullback_add_two_pi_mul_I' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.cylinderRealPartPullback_add_two_pi_mul_I

/-- info: 'SteklovLean.HuberOssermanHarmonic.periodic_cylinderRealPartPullback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.periodic_cylinderRealPartPullback

/-- info: 'SteklovLean.HuberOssermanHarmonic.periodic_cylinderRealPartPullback_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.periodic_cylinderRealPartPullback_angle

/-- info: 'SteklovLean.HuberOssermanHarmonic.cylinderRealPartPullbackCircle_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.cylinderRealPartPullbackCircle_coe

/-- info: 'SteklovLean.HuberOssermanHarmonic.abs_cylinderRealPartPullback_le_of_norm_target_le_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.abs_cylinderRealPartPullback_le_of_norm_target_le_rpow

/-- info: 'SteklovLean.HuberOssermanHarmonic.exists_cylinderRealPartPullback_le_of_onePole_plus_conj_normalForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.exists_cylinderRealPartPullback_le_of_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanHarmonic.continuous_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.continuous_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.continuousOn_cylinderRealPartPullback_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.continuousOn_cylinderRealPartPullback_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.continuous_cylinderRealPartPullbackCircleUncurried_Ioi_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.continuous_cylinderRealPartPullbackCircleUncurried_Ioi_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.memLp_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.memLp_cylinderRealPartPullbackCircle_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.complexPlaneCoordinatePullback_cylinderRealPartPullback_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.complexPlaneCoordinatePullback_cylinderRealPartPullback_eq

/-- info: 'SteklovLean.HuberOssermanHarmonic.flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero

/-- info: 'SteklovLean.HuberOssermanHarmonic.flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.flatCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.harmonicOnNhd_cylinderRealPartPullback_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.harmonicOnNhd_cylinderRealPartPullback_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.conformalComplexLaplacian_eq_zero_of_analyticOnNhd_tail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.conformalComplexLaplacian_eq_zero_of_analyticOnNhd_tail

/-- info: 'SteklovLean.HuberOssermanHarmonic.exists_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanHarmonic.exists_conformalCoordinateLaplacian_cylinderRealPartPullback_eq_zero_of_meromorphicAt

end AxiomCheck
