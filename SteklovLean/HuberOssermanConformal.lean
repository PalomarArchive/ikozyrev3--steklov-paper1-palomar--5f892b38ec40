module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-!
# Coordinate conformal-Laplacian arithmetic for the Huber--Osserman route

This file proves the elementary two-dimensional coordinate identity behind the conformal
harmonic-transfer stage.  It uses the literal coordinate formula
`lambda⁻¹ (u_tt + u_thetatheta)` and proves that its vanishing is equivalent to vanishing of the
flat coordinate expression when `lambda` is nonzero.  It does **not** construct a Riemannian
metric, a conformal chart of a geometric end, or a Laplace--Beltrami operator; a later geometric
bridge must prove that its operator has this displayed coordinate formula before this lemma can
be used for Paper 1.
-/

noncomputable section

open scoped Topology
open scoped InnerProductSpace
open InnerProductSpace
open Laplacian
open Filter

namespace SteklovLean.HuberOssermanConformal

/-- The two coordinate unit directions on the cylinder cover. -/
def longitudinalDirection : ℝ × ℝ := (1, 0)
def angularDirection : ℝ × ℝ := (0, 1)

/-- The literal second-order flat coordinate expression, written using Mathlib's Fréchet
derivative.  No differentiability is hidden in this definition: applications must establish the
appropriate derivative facts separately. -/
def flatCoordinateLaplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) p longitudinalDirection longitudinalDirection +
    fderiv ℝ (fderiv ℝ u) p angularDirection angularDirection

/-- Pull a complex-plane scalar field back to the real cylinder coordinates.  The map is the
standard real-linear identification `(t, θ) ↦ t + θ I`; this is a flat coordinate construction,
not a chart of a geometric end. -/
def complexPlaneCoordinatePullback (u : ℂ → ℝ) : ℝ × ℝ → ℝ :=
  u ∘ Complex.equivRealProdCLM.symm

/-- The displayed coordinate expression for a two-dimensional conformal metric
`lambda (dt² + dtheta²)`.  This is only the coordinate-side expression; it is deliberately not
named as a geometric Laplace--Beltrami operator. -/
def conformalCoordinateLaplacian (lambda : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (lambda p)⁻¹ * flatCoordinateLaplacian u p

/-- The exact positive conformal factor of the flat pole-coordinate model.  This is a scalar
coordinate function only; it is not asserted to be the induced factor of a geometric end. -/
def modelConformalCoordinateFactor (p : ℝ × ℝ) : ℝ :=
  Real.exp (2 * p.1)

theorem modelConformalCoordinateFactor_pos (p : ℝ × ℝ) :
    0 < modelConformalCoordinateFactor p := by
  exact Real.exp_pos _

/-- The same scalar factor after descending the angular cover to the actual flat quotient
`ℝ × AddCircle (2π)`.  It is still a coordinate model function, not an induced density. -/
def modelConformalCoordinateFactorCircle
    (p : ℝ × AddCircle (2 * Real.pi)) : ℝ :=
  Real.exp (2 * p.1)

theorem modelConformalCoordinateFactorCircle_coe (t θ : ℝ) :
    modelConformalCoordinateFactorCircle (t, (θ : AddCircle (2 * Real.pi))) =
      modelConformalCoordinateFactor (t, θ) := by
  rfl

theorem modelConformalCoordinateFactorCircle_pos
    (p : ℝ × AddCircle (2 * Real.pi)) :
    0 < modelConformalCoordinateFactorCircle p := by
  exact Real.exp_pos _

/- The same flat model factor on the complex cylinder coordinate `z = t + I theta`.  This is a
   coordinate function only; it is not an intrinsic conformal factor of a geometric end. -/
def modelConformalComplexFactor (z : ℂ) : ℝ :=
  Real.exp (2 * z.re)

theorem modelConformalComplexFactor_pos (z : ℂ) :
    0 < modelConformalComplexFactor z := by
  exact Real.exp_pos _

/-- Under the standard real-linear cylinder identification, the complex and real model factors
agree exactly.  This is a naming bridge between the two flat APIs, not a geometric chart theorem.
-/
theorem modelConformalComplexFactor_equivRealProdCLM_symm (p : ℝ × ℝ) :
    modelConformalComplexFactor (Complex.equivRealProdCLM.symm p) =
      modelConformalCoordinateFactor p := by
  rfl

theorem continuous_modelConformalCoordinateFactorCircle :
    Continuous modelConformalCoordinateFactorCircle := by
  exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)

/- The cover version is continuous as well.  This is a scalar model fact needed when the
   conformal factor is packaged on the explicit `WithLp 2` cylinder carrier. -/
theorem continuous_modelConformalCoordinateFactor :
    Continuous modelConformalCoordinateFactor := by
  unfold modelConformalCoordinateFactor
  fun_prop

/-- Multiplying the conformal coordinate expression by its nonzero factor recovers the flat
expression exactly. -/
theorem mul_conformalCoordinateLaplacian (lambda : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (hlambda : lambda p ≠ 0) :
    lambda p * conformalCoordinateLaplacian lambda u p = flatCoordinateLaplacian u p := by
  rw [conformalCoordinateLaplacian]
  field_simp

/-- At a point with positive conformal factor, the literal two-dimensional conformal coordinate
expression vanishes exactly when the flat coordinate Laplacian vanishes. -/
theorem conformalCoordinateLaplacian_eq_zero_iff (lambda : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (hlambda : 0 < lambda p) :
    conformalCoordinateLaplacian lambda u p = 0 ↔ flatCoordinateLaplacian u p = 0 := by
  constructor
  · intro h
    have hmul := mul_conformalCoordinateLaplacian lambda u p (ne_of_gt hlambda)
    have hzero : 0 = flatCoordinateLaplacian u p := by simpa [h] using hmul
    exact hzero.symm
  · intro h
    simp [conformalCoordinateLaplacian, h]

/- The pointwise zero-set equivalence composes over the whole real cylinder when positivity is
   supplied everywhere.  This is the exact domain-level flat transfer available before any
   geometric metric or end chart is constructed. -/
theorem conformalCoordinateLaplacian_eq_zero_iff_forall_of_pos
    (lambda : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (hlambda : ∀ p, 0 < lambda p) :
    (∀ p, conformalCoordinateLaplacian lambda u p = 0) ↔
      ∀ p, flatCoordinateLaplacian u p = 0 := by
  constructor
  · intro h p
    exact (conformalCoordinateLaplacian_eq_zero_iff lambda u p (hlambda p)).1 (h p)
  · intro h p
    exact (conformalCoordinateLaplacian_eq_zero_iff lambda u p (hlambda p)).2 (h p)

/-- In the explicit flat model, the displayed conformal-coordinate Laplacian has exactly the
flat-cylinder zero set.  The statement remains a coordinate calculation and does not identify
the operator with a geometric Laplace--Beltrami operator. -/
theorem conformalCoordinateLaplacian_model_eq_zero_iff
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    conformalCoordinateLaplacian modelConformalCoordinateFactor u p = 0 ↔
      flatCoordinateLaplacian u p = 0 := by
  exact conformalCoordinateLaplacian_eq_zero_iff modelConformalCoordinateFactor u p
    (modelConformalCoordinateFactor_pos p)

/-- The same displayed conformal expression, now over Mathlib's complex plane and its actual
flat `laplacian`.  The complex coordinate is the flat identification `t + I theta`; this still
does not assert that a geometric end has this formula. -/
def conformalComplexLaplacian (lambda : ℂ → ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  (lambda z)⁻¹ * (Δ u) z

/-- A positive coordinate conformal factor does not change the zero set of the actual Mathlib
flat Laplacian. -/
theorem conformalComplexLaplacian_eq_zero_iff (lambda : ℂ → ℝ) (u : ℂ → ℝ)
    (z : ℂ) (hlambda : 0 < lambda z) :
    conformalComplexLaplacian lambda u z = 0 ↔ (Δ u) z = 0 := by
  constructor
  · intro h
    have hmul : lambda z * conformalComplexLaplacian lambda u z = (Δ u) z := by
      rw [conformalComplexLaplacian]
      field_simp
    have hzero : 0 = (Δ u) z := by simpa [h] using hmul
    exact hzero.symm
  · intro h
    simp [conformalComplexLaplacian, h]

/- The pointwise equivalence composes over the whole complex cylinder when positivity is supplied
globally. This remains the displayed flat coordinate expression, not a geometric Laplace--Beltrami
operator. -/
theorem conformalComplexLaplacian_eq_zero_iff_forall_of_pos
    (lambda : ℂ → ℝ) (u : ℂ → ℝ) (hlambda : ∀ z, 0 < lambda z) :
    (∀ z, conformalComplexLaplacian lambda u z = 0) ↔ ∀ z, (Δ u) z = 0 := by
  constructor
  · intro h z
    exact (conformalComplexLaplacian_eq_zero_iff lambda u z (hlambda z)).1 (h z)
  · intro h z
    exact (conformalComplexLaplacian_eq_zero_iff lambda u z (hlambda z)).2 (h z)

/- The coordinate expression above agrees with Mathlib's actual flat complex-plane Laplacian
after the standard real-linear identification.  This is the exact analytic part of the conformal
transfer; no induced geometric metric or Huber--Osserman identification is used. -/
theorem flatCoordinateLaplacian_complexPlaneCoordinatePullback
    (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    flatCoordinateLaplacian (complexPlaneCoordinatePullback u) p =
      (Δ u) (Complex.equivRealProdCLM.symm p) := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right L hu p
    (i := 2) (by norm_num)
  have hlong := congrArg (fun h => h ![longitudinalDirection, longitudinalDirection]) hcomp
  have hang := congrArg (fun h => h ![angularDirection, angularDirection]) hcomp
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
      fderiv ℝ (fderiv ℝ (u ∘ L)) p angularDirection angularDirection = _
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
  change _ = Δ u (L p)
  simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hlong_vec, hang_vec] using hlap.symm

/- The real-coordinate and complex-plane conformal expressions are the same scalar operator
under this identification.  This is a bookkeeping bridge between the two flat APIs; it does not
assert that either expression is the Laplace--Beltrami operator of a geometric end. -/
theorem conformalCoordinateLaplacian_complexPlaneCoordinatePullback_eq
    (lambda : ℝ × ℝ → ℝ) (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    conformalCoordinateLaplacian lambda (complexPlaneCoordinatePullback u) p =
      conformalComplexLaplacian (lambda ∘ Complex.equivRealProdCLM) u
        (Complex.equivRealProdCLM.symm p) := by
  rw [conformalCoordinateLaplacian, conformalComplexLaplacian,
    flatCoordinateLaplacian_complexPlaneCoordinatePullback u hu p]
  rfl

/- The exact flat-to-conformal transfer is now stated over the whole cylinder for the named
model factor.  The complex-plane field and its real-cylinder pullback are related only by the
explicit linear equivalence; no geometric end chart or intrinsic Laplace--Beltrami operator is
introduced. -/
theorem conformalCoordinateLaplacian_model_complexPlaneCoordinatePullback_eq_zero_iff_forall
    (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) :
    (∀ p, conformalCoordinateLaplacian modelConformalCoordinateFactor
      (complexPlaneCoordinatePullback u) p = 0) ↔
      ∀ z, (Δ u) z = 0 := by
  constructor
  · intro h z
    have hflat := (conformalCoordinateLaplacian_eq_zero_iff
      modelConformalCoordinateFactor (complexPlaneCoordinatePullback u)
      (Complex.equivRealProdCLM z) (modelConformalCoordinateFactor_pos _)).1
      (h (Complex.equivRealProdCLM z))
    rw [flatCoordinateLaplacian_complexPlaneCoordinatePullback u hu] at hflat
    rw [Complex.equivRealProdCLM.symm_apply_apply] at hflat
    exact hflat
  · intro h p
    apply (conformalCoordinateLaplacian_eq_zero_iff
      modelConformalCoordinateFactor (complexPlaneCoordinatePullback u) p
      (modelConformalCoordinateFactor_pos p)).2
    rw [flatCoordinateLaplacian_complexPlaneCoordinatePullback u hu]
    exact h _

/-- Every Mathlib-flat harmonic real function is annihilated by the displayed positive conformal
coordinate expression.  This is the compiled flat consumer for a future proof that an end
Laplacian has this coordinate formula. -/
theorem conformalComplexLaplacian_eq_zero_of_harmonicAt (lambda : ℂ → ℝ) (u : ℂ → ℝ)
    (z : ℂ) (hlambda : 0 < lambda z) (hu : HarmonicAt u z) :
    conformalComplexLaplacian lambda u z = 0 :=
  (conformalComplexLaplacian_eq_zero_iff lambda u z hlambda).2 hu.2.eq_of_nhds

/-- A Mathlib-flat harmonic field is annihilated by the explicitly named complex-cylinder model
factor.  The result is still only the displayed flat coordinate expression, not a geometric
Laplace--Beltrami theorem. -/
theorem conformalComplexLaplacian_modelFactor_eq_zero_of_harmonicAt
    (u : ℂ → ℝ) (z : ℂ) (hu : HarmonicAt u z) :
    conformalComplexLaplacian modelConformalComplexFactor u z = 0 := by
  exact conformalComplexLaplacian_eq_zero_of_harmonicAt modelConformalComplexFactor u z
    (modelConformalComplexFactor_pos z) hu

/-- On a neighbourhood where the displayed conformal factor stays positive, Mathlib harmonicity
is exactly equivalent to vanishing of the displayed conformal coordinate Laplacian.  This is a
germ-level analytic transfer, not an assertion that a geometric metric has this coordinate
formula or that a Huber--Osserman chart exists. -/
theorem harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero
    (lambda : ℂ → ℝ) (u : ℂ → ℝ) (z : ℂ)
    (hlambda : ∀ᶠ w in 𝓝 z, 0 < lambda w) :
    HarmonicAt u z ↔ ContDiffAt ℝ 2 u z ∧
      ∀ᶠ w in 𝓝 z, conformalComplexLaplacian lambda u w = 0 := by
  constructor
  · rintro ⟨huRegular, huHarmonic⟩
    refine ⟨huRegular, ?_⟩
    filter_upwards [huHarmonic, hlambda] with w hw hpos
    exact (conformalComplexLaplacian_eq_zero_iff lambda u w hpos).2 hw
  · rintro ⟨huRegular, huConformal⟩
    refine ⟨huRegular, ?_⟩
    filter_upwards [huConformal, hlambda] with w hw hpos
    exact (conformalComplexLaplacian_eq_zero_iff lambda u w hpos).1 hw

/-- A continuous conformal factor that is positive at the chosen point supplies the neighbourhood
positivity needed for the exact harmonic-transfer equivalence.  No geometric positivity or
conformal-coordinate construction is inferred by this local coordinate lemma. -/
theorem harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero_of_continuousAt
    (lambda : ℂ → ℝ) (u : ℂ → ℝ) (z : ℂ) (hlambda_cont : ContinuousAt lambda z)
    (hlambda_pos : 0 < lambda z) :
    HarmonicAt u z ↔ ContDiffAt ℝ 2 u z ∧
      ∀ᶠ w in 𝓝 z, conformalComplexLaplacian lambda u w = 0 :=
  harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero lambda u z
    (hlambda_cont.eventually (eventually_gt_nhds hlambda_pos))

end SteklovLean.HuberOssermanConformal

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactor_pos

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_coe

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalCoordinateFactorCircle_pos

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalComplexFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalComplexFactor_pos

/-- info: 'SteklovLean.HuberOssermanConformal.modelConformalComplexFactor_equivRealProdCLM_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.modelConformalComplexFactor_equivRealProdCLM_symm

/-- info: 'SteklovLean.HuberOssermanConformal.continuous_modelConformalCoordinateFactorCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.continuous_modelConformalCoordinateFactorCircle

/-- info: 'SteklovLean.HuberOssermanConformal.continuous_modelConformalCoordinateFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.continuous_modelConformalCoordinateFactor

/-- info: 'SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_model_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_model_eq_zero_iff

/-- info: 'SteklovLean.HuberOssermanConformal.mul_conformalCoordinateLaplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.mul_conformalCoordinateLaplacian

/-- info: 'SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_eq_zero_iff

/-- info: 'SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_eq_zero_iff_forall_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_eq_zero_iff_forall_of_pos

/-- info: 'SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_model_complexPlaneCoordinatePullback_eq_zero_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_model_complexPlaneCoordinatePullback_eq_zero_iff_forall

/-- info: 'SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_iff

/-- info: 'SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_iff_forall_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_iff_forall_of_pos

/-- info: 'SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_modelFactor_eq_zero_of_harmonicAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_modelFactor_eq_zero_of_harmonicAt

/-- info: 'SteklovLean.HuberOssermanConformal.flatCoordinateLaplacian_complexPlaneCoordinatePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.flatCoordinateLaplacian_complexPlaneCoordinatePullback

/-- info: 'SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_complexPlaneCoordinatePullback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalCoordinateLaplacian_complexPlaneCoordinatePullback_eq

/-- info: 'SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_of_harmonicAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.conformalComplexLaplacian_eq_zero_of_harmonicAt

/-- info: 'SteklovLean.HuberOssermanConformal.harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero

/-- info: 'SteklovLean.HuberOssermanConformal.harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero_of_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanConformal.harmonicAt_iff_eventually_conformalComplexLaplacian_eq_zero_of_continuousAt

end AxiomCheck
