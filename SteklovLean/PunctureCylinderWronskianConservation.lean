module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CylinderWronskianConservation
public import SteklovLean.HarmonicPunctureGradient
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.PunctureCylinderHarmonic
public import SteklovLean.PuncturePrincipalParts

@[expose] public section

/-!
# Wronskian conservation after the puncture-cylinder cover

Two harmonic functions on a punctured disk pull back through
`z = exp(-t-iθ)` to classical harmonic functions on the corresponding open
half-cylinder.  This file applies the local rectangle Green identity to prove
that their literal angular Wronskian integral is independent of `t` on that
whole half-cylinder.
-/

open Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Laplacian Real

noncomputable section
set_option maxHeartbeats 800000

namespace SteklovLean.PunctureCylinderWronskianConservation

open SteklovLean.CylinderWronskianConservation
open SteklovLean.HarmonicPunctureGradient
open SteklovLean.HuberOssermanBridge
open SteklovLean.PunctureCylinderHarmonic

/-- The open complex half-plane covering a punctured disk of radius `R`. -/
def cylinderHalfPlane (R : ℝ) : Set ℂ :=
  {w | -Real.log R < w.re}

/-- Pullback of a punctured-disk scalar to the complex cylinder plane. -/
def punctureCylinderLift (f : ℂ → ℝ) : ℂ → ℝ :=
  fun w ↦ f (Complex.exp (-w))

theorem isOpen_cylinderHalfPlane (R : ℝ) : IsOpen (cylinderHalfPlane R) := by
  unfold cylinderHalfPlane
  exact isOpen_lt continuous_const Complex.continuous_re

theorem exp_neg_mem_puncturedDisk {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ cylinderHalfPlane R) :
    Complex.exp (-w) ∈ ball (0 : ℂ) R \ {0} := by
  constructor
  · rw [mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re]
    have he : Real.exp (-w.re) < Real.exp (Real.log R) :=
      Real.exp_lt_exp.mpr (by
        change -Real.log R < w.re at hw
        linarith)
    rwa [Real.exp_log hR] at he
  · simpa using Complex.exp_ne_zero (-w)

/-- Harmonicity survives the literal puncture-cylinder covering on the full
open half-plane. -/
theorem harmonicOnNhd_punctureCylinderLift {f : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hf : HarmonicOnNhd f (ball (0 : ℂ) R \ {0})) :
    HarmonicOnNhd (punctureCylinderLift f) (cylinderHalfPlane R) := by
  intro w hw
  unfold punctureCylinderLift
  exact harmonicAt_comp_analytic (hf _ (exp_neg_mem_puncturedDisk hR hw))
    (analyticAt_cexp.comp analyticAt_id.neg)

private theorem cylinderPoint_mem_halfPlane_of_mem_uIcc {R a b : ℝ}
    (ha : -Real.log R < a) (hb : -Real.log R < b)
    {t : ℝ} (ht : t ∈ Set.uIcc a b) (θ : ℝ) :
    PuncturePrincipalParts.cylinderPoint t θ ∈ cylinderHalfPlane R := by
  have htt : -Real.log R < t := by
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at ht
      exact ha.trans_le ht.1
    · rw [Set.uIcc_of_ge hba] at ht
      exact hb.trans_le ht.1
  simpa [cylinderHalfPlane, PuncturePrincipalParts.cylinderPoint] using htt

private theorem cylinderPoint_t_hasDerivAt (t θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ PuncturePrincipalParts.cylinderPoint s θ) 1 t := by
  simpa [PuncturePrincipalParts.cylinderPoint] using
    (((hasDerivAt_id (t : ℂ)).const_add
      (Complex.I * (θ : ℂ))).comp_ofReal)

private theorem cylinderPoint_θ_hasDerivAt (t θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ PuncturePrincipalParts.cylinderPoint t φ) Complex.I θ := by
  simpa [PuncturePrincipalParts.cylinderPoint] using
    ((((hasDerivAt_id (θ : ℂ)).const_mul Complex.I).const_add (t : ℂ)).comp_ofReal)

private theorem punctureCylinderLift_cylinderPoint (f : ℂ → ℝ) (t θ : ℝ) :
    punctureCylinderLift f (PuncturePrincipalParts.cylinderPoint t θ) =
      f (cylinderPunctureCoord t θ) := by
  unfold punctureCylinderLift PuncturePrincipalParts.cylinderPoint cylinderPunctureCoord
  congr 2

/-- The literal Wronskian integral of two punctured-disk harmonic functions
has the same value at any two cuts lying in the cylinder chart. -/
theorem integral_punctureCylinder_wronskian_eq
    {f g : ℂ → ℝ} {R a b : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) R \ {0}))
    (hg : HarmonicOnNhd g (ball (0 : ℂ) R \ {0}))
    (ha : -Real.log R < a) (hb : -Real.log R < b) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (cylinderPunctureCoord b θ) *
            deriv (fun s ↦ f (cylinderPunctureCoord s θ)) b -
          f (cylinderPunctureCoord b θ) *
            deriv (fun s ↦ g (cylinderPunctureCoord s θ)) b) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (cylinderPunctureCoord a θ) *
            deriv (fun s ↦ f (cylinderPunctureCoord s θ)) a -
          f (cylinderPunctureCoord a θ) *
            deriv (fun s ↦ g (cylinderPunctureCoord s θ)) a := by
  let D := cylinderHalfPlane R
  let Wf := punctureCylinderLift f
  let Wg := punctureCylinderLift g
  let C : ℝ → ℝ → ℂ := fun t θ ↦ PuncturePrincipalParts.cylinderPoint t θ
  let U : ℝ → ℝ → ℝ := fun t θ ↦ Wf (C t θ)
  let Ut : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ Wf (C t θ) 1
  let Utt : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ (fderiv ℝ Wf) (C t θ) 1 1
  let Uθ : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ Wf (C t θ) Complex.I
  let Uθθ : ℝ → ℝ → ℝ := fun t θ ↦
    fderiv ℝ (fderiv ℝ Wf) (C t θ) Complex.I Complex.I
  let V : ℝ → ℝ → ℝ := fun t θ ↦ Wg (C t θ)
  let Vt : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ Wg (C t θ) 1
  let Vtt : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ (fderiv ℝ Wg) (C t θ) 1 1
  let Vθ : ℝ → ℝ → ℝ := fun t θ ↦ fderiv ℝ Wg (C t θ) Complex.I
  let Vθθ : ℝ → ℝ → ℝ := fun t θ ↦
    fderiv ℝ (fderiv ℝ Wg) (C t θ) Complex.I Complex.I
  let K : Set (ℝ × ℝ) :=
    Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
  have hDf : HarmonicOnNhd Wf D :=
    harmonicOnNhd_punctureCylinderLift hR hf
  have hDg : HarmonicOnNhd Wg D :=
    harmonicOnNhd_punctureCylinderLift hR hg
  have hDopen : IsOpen D := isOpen_cylinderHalfPlane R
  have hCcont : Continuous (fun x : ℝ × ℝ ↦ C x.1 x.2) := by
    dsimp only [C, PuncturePrincipalParts.cylinderPoint]
    fun_prop
  have hCK : MapsTo (fun x : ℝ × ℝ ↦ C x.1 x.2) K D := by
    intro x hx
    exact cylinderPoint_mem_halfPlane_of_mem_uIcc ha hb hx.1 x.2
  have hCDf : ContDiffOn ℝ 2 Wf D := hDf.contDiffOn
  have hCDg : ContDiffOn ℝ 2 Wg D := hDg.contDiffOn
  have hD1f : ContDiffOn ℝ 1 (fderiv ℝ Wf) D :=
    hCDf.fderiv_of_isOpen hDopen (by norm_num)
  have hD1g : ContDiffOn ℝ 1 (fderiv ℝ Wg) D :=
    hCDg.fderiv_of_isOpen hDopen (by norm_num)
  have hD2f : ContinuousOn (fderiv ℝ (fderiv ℝ Wf)) D :=
    hD1f.continuousOn_fderiv_of_isOpen hDopen (by norm_num)
  have hD2g : ContinuousOn (fderiv ℝ (fderiv ℝ Wg)) D :=
    hD1g.continuousOn_fderiv_of_isOpen hDopen (by norm_num)
  have hCOn : ContinuousOn (fun x : ℝ × ℝ ↦ C x.1 x.2) K := hCcont.continuousOn
  have hcU : ContinuousOn (fun x : ℝ × ℝ ↦ U x.1 x.2) K :=
    hCDf.continuousOn.comp hCOn hCK
  have hcUt : ContinuousOn (fun x : ℝ × ℝ ↦ Ut x.1 x.2) K :=
    (hD1f.continuousOn.clm_apply continuousOn_const).comp hCOn hCK
  have hcUtt : ContinuousOn (fun x : ℝ × ℝ ↦ Utt x.1 x.2) K :=
    ((hD2f.clm_apply continuousOn_const).clm_apply continuousOn_const).comp hCOn hCK
  have hcUθθ : ContinuousOn (fun x : ℝ × ℝ ↦ Uθθ x.1 x.2) K :=
    ((hD2f.clm_apply continuousOn_const).clm_apply continuousOn_const).comp hCOn hCK
  have hcV : ContinuousOn (fun x : ℝ × ℝ ↦ V x.1 x.2) K :=
    hCDg.continuousOn.comp hCOn hCK
  have hcVt : ContinuousOn (fun x : ℝ × ℝ ↦ Vt x.1 x.2) K :=
    (hD1g.continuousOn.clm_apply continuousOn_const).comp hCOn hCK
  have hcVtt : ContinuousOn (fun x : ℝ × ℝ ↦ Vtt x.1 x.2) K :=
    ((hD2g.clm_apply continuousOn_const).clm_apply continuousOn_const).comp hCOn hCK
  have hcVθθ : ContinuousOn (fun x : ℝ × ℝ ↦ Vθθ x.1 x.2) K :=
    ((hD2g.clm_apply continuousOn_const).clm_apply continuousOn_const).comp hCOn hCK
  have hpoint (t : ℝ) (ht : t ∈ Set.uIcc a b) (θ : ℝ) : C t θ ∈ D :=
    cylinderPoint_mem_halfPlane_of_mem_uIcc ha hb ht θ
  have hU_t_all (t : ℝ) (ht : t ∈ Set.uIcc a b) (θ : ℝ) :
      HasDerivAt (fun s ↦ U s θ) (Ut t θ) t := by
    have hout : HasFDerivAt Wf (fderiv ℝ Wf (C t θ)) (C t θ) :=
      ((hDf _ (hpoint t ht θ)).1.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (Wf ∘ fun s : ℝ ↦ C s θ)
        (fderiv ℝ Wf (C t θ) 1) t :=
      hout.comp_hasDerivAt t (cylinderPoint_t_hasDerivAt t θ)
    change HasDerivAt (fun s ↦ Wf (C s θ)) (fderiv ℝ Wf (C t θ) 1) t
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hU_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ U s θ) (Ut t θ) t := by
    intro t ht θ _
    exact hU_t_all t ht θ
  have hUt_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ Ut s θ) (Utt t θ) t := by
    intro t ht θ _
    change HasDerivAt (fun s ↦ fderiv ℝ Wf (C s θ) 1)
      (fderiv ℝ (fderiv ℝ Wf) (C t θ) 1 1) t
    have hd : DifferentiableAt ℝ (fderiv ℝ Wf) (C t θ) :=
      (((hDf _ (hpoint t ht θ)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt t
        (cylinderPoint_t_hasDerivAt t θ)).clm_apply (hasDerivAt_const t 1)
  have hU_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ ↦ U t φ) (Uθ t θ) θ := by
    intro t ht θ _
    change HasDerivAt (fun φ ↦ Wf (C t φ)) (fderiv ℝ Wf (C t θ) Complex.I) θ
    have hout : HasFDerivAt Wf (fderiv ℝ Wf (C t θ)) (C t θ) :=
      ((hDf _ (hpoint t ht θ)).1.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (Wf ∘ C t)
        (fderiv ℝ Wf (C t θ) Complex.I) θ :=
      hout.comp_hasDerivAt θ (cylinderPoint_θ_hasDerivAt t θ)
    change HasDerivAt (fun φ ↦ Wf (C t φ))
      (fderiv ℝ Wf (C t θ) Complex.I) θ
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hUθ_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ ↦ Uθ t φ) (Uθθ t θ) θ := by
    intro t ht θ _
    change HasDerivAt (fun φ ↦ fderiv ℝ Wf (C t φ) Complex.I)
      (fderiv ℝ (fderiv ℝ Wf) (C t θ) Complex.I Complex.I) θ
    have hd : DifferentiableAt ℝ (fderiv ℝ Wf) (C t θ) :=
      (((hDf _ (hpoint t ht θ)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt θ
        (cylinderPoint_θ_hasDerivAt t θ)).clm_apply (hasDerivAt_const θ Complex.I)
  have hV_t_all (t : ℝ) (ht : t ∈ Set.uIcc a b) (θ : ℝ) :
      HasDerivAt (fun s ↦ V s θ) (Vt t θ) t := by
    have hout : HasFDerivAt Wg (fderiv ℝ Wg (C t θ)) (C t θ) :=
      ((hDg _ (hpoint t ht θ)).1.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (Wg ∘ fun s : ℝ ↦ C s θ)
        (fderiv ℝ Wg (C t θ) 1) t :=
      hout.comp_hasDerivAt t (cylinderPoint_t_hasDerivAt t θ)
    change HasDerivAt (fun s ↦ Wg (C s θ)) (fderiv ℝ Wg (C t θ) 1) t
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hV_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ V s θ) (Vt t θ) t := by
    intro t ht θ _
    exact hV_t_all t ht θ
  have hVt_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ Vt s θ) (Vtt t θ) t := by
    intro t ht θ _
    change HasDerivAt (fun s ↦ fderiv ℝ Wg (C s θ) 1)
      (fderiv ℝ (fderiv ℝ Wg) (C t θ) 1 1) t
    have hd : DifferentiableAt ℝ (fderiv ℝ Wg) (C t θ) :=
      (((hDg _ (hpoint t ht θ)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt t
        (cylinderPoint_t_hasDerivAt t θ)).clm_apply (hasDerivAt_const t 1)
  have hV_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ ↦ V t φ) (Vθ t θ) θ := by
    intro t ht θ _
    change HasDerivAt (fun φ ↦ Wg (C t φ)) (fderiv ℝ Wg (C t θ) Complex.I) θ
    have hout : HasFDerivAt Wg (fderiv ℝ Wg (C t θ)) (C t θ) :=
      ((hDg _ (hpoint t ht θ)).1.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (Wg ∘ C t)
        (fderiv ℝ Wg (C t θ) Complex.I) θ :=
      hout.comp_hasDerivAt θ (cylinderPoint_θ_hasDerivAt t θ)
    change HasDerivAt (fun φ ↦ Wg (C t φ))
      (fderiv ℝ Wg (C t θ) Complex.I) θ
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hVθ_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ ↦ Vθ t φ) (Vθθ t θ) θ := by
    intro t ht θ _
    change HasDerivAt (fun φ ↦ fderiv ℝ Wg (C t φ) Complex.I)
      (fderiv ℝ (fderiv ℝ Wg) (C t θ) Complex.I Complex.I) θ
    have hd : DifferentiableAt ℝ (fderiv ℝ Wg) (C t θ) :=
      (((hDg _ (hpoint t ht θ)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt θ
        (cylinderPoint_θ_hasDerivAt t θ)).clm_apply (hasDerivAt_const θ Complex.I)
  have hUper : ∀ t ∈ Set.uIcc a b, U t 0 = U t (2 * Real.pi) := by
    intro t _
    simp only [U, Wf, C, punctureCylinderLift_cylinderPoint]
    rw [show cylinderPunctureCoord t (2 * Real.pi) =
      cylinderPunctureCoord t 0 by
        simpa using (cylinderPunctureCoord_add_two_pi t 0)]
  have hVper : ∀ t ∈ Set.uIcc a b, V t 0 = V t (2 * Real.pi) := by
    intro t _
    simp only [V, Wg, C, punctureCylinderLift_cylinderPoint]
    rw [show cylinderPunctureCoord t (2 * Real.pi) =
      cylinderPunctureCoord t 0 by
        simpa using (cylinderPunctureCoord_add_two_pi t 0)]
  have hUθper : ∀ t ∈ Set.uIcc a b, Uθ t 0 = Uθ t (2 * Real.pi) := by
    intro t ht
    have hAt : HasDerivAt (fun φ ↦ U t φ) (Uθ t (2 * Real.pi))
        (0 + 2 * Real.pi) := by
      simpa using hU_θ t ht (2 * Real.pi) Set.right_mem_uIcc
    have hshift := hAt.comp 0 ((hasDerivAt_id 0).add_const (2 * Real.pi))
    have hperiod : (fun s : ℝ ↦ U t (s + 2 * Real.pi)) = fun s ↦ U t s := by
      funext s
      simp only [U, Wf, C, punctureCylinderLift_cylinderPoint]
      rw [cylinderPunctureCoord_add_two_pi]
    have hshift' : HasDerivAt (fun s : ℝ ↦ U t (s + 2 * Real.pi))
        (Uθ t (2 * Real.pi)) 0 := by
      have hs := hshift.congr_deriv (mul_one _)
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hperiod] at hshift'
    exact (hU_θ t ht 0 Set.left_mem_uIcc).unique hshift'
  have hVθper : ∀ t ∈ Set.uIcc a b, Vθ t 0 = Vθ t (2 * Real.pi) := by
    intro t ht
    have hAt : HasDerivAt (fun φ ↦ V t φ) (Vθ t (2 * Real.pi))
        (0 + 2 * Real.pi) := by
      simpa using hV_θ t ht (2 * Real.pi) Set.right_mem_uIcc
    have hshift := hAt.comp 0 ((hasDerivAt_id 0).add_const (2 * Real.pi))
    have hperiod : (fun s : ℝ ↦ V t (s + 2 * Real.pi)) = fun s ↦ V t s := by
      funext s
      simp only [V, Wg, C, punctureCylinderLift_cylinderPoint]
      rw [cylinderPunctureCoord_add_two_pi]
    have hshift' : HasDerivAt (fun s : ℝ ↦ V t (s + 2 * Real.pi))
        (Vθ t (2 * Real.pi)) 0 := by
      have hs := hshift.congr_deriv (mul_one _)
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hperiod] at hshift'
    exact (hV_θ t ht 0 Set.left_mem_uIcc).unique hshift'
  have hUpde : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Utt t θ + Uθθ t θ = 0 := by
    intro t ht θ _
    have hz := (hDf _ (hpoint t ht θ)).2.self_of_nhds
    rw [cylinder_laplacian] at hz
    exact hz
  have hVpde : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Vtt t θ + Vθθ t θ = 0 := by
    intro t ht θ _
    have hz := (hDg _ (hpoint t ht θ)).2.self_of_nhds
    rw [cylinder_laplacian] at hz
    exact hz
  have hmain := integral_wronskian_eq_of_local
    U Ut Utt Uθ Uθθ V Vt Vtt Vθ Vθθ (2 * Real.pi) a b
    hU_t hUt_t hV_t hVt_t hU_θ hUθ_θ hV_θ hVθ_θ
    hcU hcUt hcUtt hcUθθ hcV hcVt hcVtt hcVθθ
    hUper hUθper hVper hVθper hUpde hVpde
  have hUb (θ : ℝ) := (hU_t_all b Set.right_mem_uIcc θ).deriv
  have hVb (θ : ℝ) := (hV_t_all b Set.right_mem_uIcc θ).deriv
  have hUa (θ : ℝ) := (hU_t_all a Set.left_mem_uIcc θ).deriv
  have hVa (θ : ℝ) := (hV_t_all a Set.left_mem_uIcc θ).deriv
  have hUb' (θ : ℝ) : deriv (fun s ↦ f (cylinderPunctureCoord s θ)) b = Ut b θ := by
    simpa only [U, Wf, C, punctureCylinderLift_cylinderPoint] using hUb θ
  have hVb' (θ : ℝ) : deriv (fun s ↦ g (cylinderPunctureCoord s θ)) b = Vt b θ := by
    simpa only [V, Wg, C, punctureCylinderLift_cylinderPoint] using hVb θ
  have hUa' (θ : ℝ) : deriv (fun s ↦ f (cylinderPunctureCoord s θ)) a = Ut a θ := by
    simpa only [U, Wf, C, punctureCylinderLift_cylinderPoint] using hUa θ
  have hVa' (θ : ℝ) : deriv (fun s ↦ g (cylinderPunctureCoord s θ)) a = Vt a θ := by
    simpa only [V, Wg, C, punctureCylinderLift_cylinderPoint] using hVa θ
  simpa only [U, V, Wf, Wg, C, punctureCylinderLift_cylinderPoint,
    hUb', hVb', hUa', hVa'] using hmain

end SteklovLean.PunctureCylinderWronskianConservation

/-! Axiom audit. -/

/-- info: 'SteklovLean.PunctureCylinderWronskianConservation.integral_punctureCylinder_wronskian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderWronskianConservation.integral_punctureCylinder_wronskian_eq
