module

public import SteklovLean.FinitePoissonClassicalJet
public import SteklovLean.PeriodicPolarScalarDescent

@[expose] public section

/-!
# Actual derivatives of a smooth tangentially periodic plane scalar

This module keeps all six product-collar derivative readings attached to one classical scalar.
Tangential periodicity is inherited by both first and ordered-second Fréchet derivatives, and the
normal/tangential slice derivatives are identified pointwise with the corresponding classical jet
slots.  The finite Poisson scalar is then shown to satisfy the periodicity hypothesis.
-/

noncomputable section

open Function
open scoped ContDiff

namespace SteklovLean.SmoothPeriodicPlaneJet

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open FullChartPlateauJetMultiplier FinitePoissonClassicalJet
open FullChartH32PoissonApproximation ProductCollarPoissonCutoff
open ProductCollarFinitePoissonField PeriodicPolarScalarDescent
open FiniteCircleSobolevSynthesis

/-- Translation by one tangential period on the canonical plane. -/
def tangentShift (T : ℝ) (x : CoordinatePlane) : CoordinatePlane :=
  x + T • coordinateAxis 1

/-- A scalar is periodic in the canonical tangential coordinate. -/
def TangentiallyPeriodic (f : CoordinatePlane → ℝ) (T : ℝ) : Prop :=
  ∀ x, f (tangentShift T x) = f x

/-- One classical coordinate derivative. -/
def coordDeriv (f : CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  fun x ↦ fderiv ℝ f x (coordinateAxis i)

/-- Differentiating a smooth tangentially periodic scalar preserves its period in every coordinate
reading, including the normal reading. -/
theorem coordDeriv_tangentiallyPeriodic {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hp : TangentiallyPeriodic f T) (i : Fin 2) :
    TangentiallyPeriodic (coordDeriv f i) T := by
  intro x
  have hs : HasFDerivAt (tangentShift T) (ContinuousLinearMap.id ℝ CoordinatePlane) x := by
    unfold tangentShift
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add_const
      (T • coordinateAxis 1 : CoordinatePlane)
  have hc := (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp x hs
  have heq : f ∘ tangentShift T = f := funext hp
  rw [heq] at hc
  have ht : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have he := hc.unique ht
  unfold coordDeriv
  rw [← he]
  simp

/-- All ordered second readings inherit the same tangential period. -/
theorem secondCoordDeriv_tangentiallyPeriodic {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ 2 f) {T : ℝ} (hp : TangentiallyPeriodic f T) (i j : Fin 2) :
    TangentiallyPeriodic (coordDeriv (coordDeriv f i) j) T := by
  have hfi : ContDiff ℝ 1 (coordDeriv f i) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact coordDeriv_tangentiallyPeriodic hfi
    (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i) j

/-- Real normal-angle slice of one plane scalar. -/
def slice (f : CoordinatePlane → ℝ) (s θ : ℝ) : ℝ := f (cle.symm (s, θ))

/-- Every slice inherits the scalar's tangential period. -/
theorem slice_periodic {f : CoordinatePlane → ℝ} {T : ℝ}
    (hp : TangentiallyPeriodic f T) (s : ℝ) : Periodic (slice f s) T := by
  unfold TangentiallyPeriodic tangentShift at hp
  intro θ
  unfold slice
  rw [show cle.symm (s, θ + T) = cle.symm (s, θ) + T • coordinateAxis 1 by
    apply cle.injective
    simp [coordinateAxis_apply, add_comm]]
  exact hp _

/-- Normal differentiation of a slice is the canonical first-coordinate Fréchet reading. -/
theorem slice_normal_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 1 f)
    (s θ : ℝ) :
    HasDerivAt (fun t ↦ slice f t θ) (slice (coordDeriv f 0) s θ) s := by
  have hpair : HasDerivAt (fun t : ℝ ↦ (t, θ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
  have hpoint := cle.symm.hasFDerivAt.comp_hasDerivAt s hpair
  have h := (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
    s hpoint
  have hv : fderiv ℝ f (cle.symm (s, θ)) (cle.symm ((1 : ℝ), (0 : ℝ))) =
      fderiv ℝ f (cle.symm (s, θ)) (coordinateAxis 0) := by rw [cle_symm_one_zero]
  have h' := h
  change HasDerivAt (fun t : ℝ ↦ f (cle.symm (t, θ)))
    (fderiv ℝ f (cle.symm (s, θ)) (cle.symm ((1 : ℝ), (0 : ℝ)))) s at h'
  rw [hv] at h'
  exact h'

/-- Tangential differentiation of a slice is the canonical second-coordinate Fréchet reading. -/
theorem slice_tangential_hasDerivAt {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 1 f)
    (s θ : ℝ) :
    HasDerivAt (slice f s) (slice (coordDeriv f 1) s θ) θ := by
  have hpair : HasDerivAt (fun t : ℝ ↦ (s, t)) (0, 1) θ :=
    (hasDerivAt_const θ s).prodMk (hasDerivAt_id θ)
  have hpoint := cle.symm.hasFDerivAt.comp_hasDerivAt θ hpair
  have h := (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
    θ hpoint
  have hv : fderiv ℝ f (cle.symm (s, θ)) (cle.symm ((0 : ℝ), (1 : ℝ))) =
      fderiv ℝ f (cle.symm (s, θ)) (coordinateAxis 1) := by rw [cle_symm_zero_one]
  have h' := h
  change HasDerivAt (fun t : ℝ ↦ f (cle.symm (s, t)))
    (fderiv ℝ f (cle.symm (s, θ)) (cle.symm ((0 : ℝ), (1 : ℝ)))) θ at h'
  rw [hv] at h'
  exact h'

/-- Both normal derivatives and all tangential derivatives of the six-slot slice jet come from the
same classical scalar. -/
theorem slice_six_derivatives {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f)
    (s θ : ℝ) :
    HasDerivAt (fun t ↦ slice f t θ) (slice (coordDeriv f 0) s θ) s ∧
    HasDerivAt (slice f s) (slice (coordDeriv f 1) s θ) θ ∧
    HasDerivAt (slice (coordDeriv f 0) s)
      (slice (coordDeriv (coordDeriv f 0) 1) s θ) θ ∧
    HasDerivAt (slice (coordDeriv f 1) s)
      (slice (coordDeriv (coordDeriv f 1) 1) s θ) θ ∧
    HasDerivAt (fun t ↦ slice (coordDeriv f 0) t θ)
      (slice (coordDeriv (coordDeriv f 0) 0) s θ) s := by
  have hfi (i : Fin 2) : ContDiff ℝ 1 (coordDeriv f i) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact ⟨slice_normal_hasDerivAt (hf.of_le (by norm_num)) s θ,
    slice_tangential_hasDerivAt (hf.of_le (by norm_num)) s θ,
    slice_tangential_hasDerivAt (hfi 0) s θ,
    slice_tangential_hasDerivAt (hfi 1) s θ,
    slice_normal_hasDerivAt (hfi 0) s θ⟩

/-- The actual finite cutoff Poisson scalar has period `2π` in its canonical tangential
coordinate. -/
theorem unscaledFinitePoisson_tangentiallyPeriodic {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    TangentiallyPeriodic (unscaledFinitePoisson ha g N i) (2 * Real.pi) := by
  intro x
  unfold unscaledFinitePoisson tangentShift
  simp [cle_apply, Pi.add_apply, Pi.smul_apply, coordinateAxis_apply]
  unfold localFinitePoissonField cutoffPoissonRealPlaneField
  congr 1
  exact finitePoissonRealPlaneField_periodic (g i) () N (x 0) (x 1)

/-- Consequently every first and ordered-second classical reading of the concrete finite Poisson
scalar has the same physical Fourier period. -/
theorem unscaledFinitePoisson_fullJet_periodic {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    TangentiallyPeriodic (unscaledFinitePoisson ha g N i) (2 * Real.pi) ∧
    (∀ j, TangentiallyPeriodic (coordDeriv (unscaledFinitePoisson ha g N i) j)
      (2 * Real.pi)) ∧
    ∀ j k, TangentiallyPeriodic
      (coordDeriv (coordDeriv (unscaledFinitePoisson ha g N i) j) k) (2 * Real.pi) := by
  have hp := unscaledFinitePoisson_tangentiallyPeriodic ha g N i
  have hf := unscaledFinitePoisson_smooth ha g N i
  exact ⟨hp, fun j ↦ coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp j,
    fun j k ↦ secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp j k⟩

end SteklovLean.SmoothPeriodicPlaneJet

section AxiomCheck

/-- info: 'SteklovLean.SmoothPeriodicPlaneJet.coordDeriv_tangentiallyPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicPlaneJet.coordDeriv_tangentiallyPeriodic

/-- info: 'SteklovLean.SmoothPeriodicPlaneJet.secondCoordDeriv_tangentiallyPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicPlaneJet.secondCoordDeriv_tangentiallyPeriodic

/-- info: 'SteklovLean.SmoothPeriodicPlaneJet.slice_six_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicPlaneJet.slice_six_derivatives

/-- info: 'SteklovLean.SmoothPeriodicPlaneJet.unscaledFinitePoisson_tangentiallyPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicPlaneJet.unscaledFinitePoisson_tangentiallyPeriodic

/-- info: 'SteklovLean.SmoothPeriodicPlaneJet.unscaledFinitePoisson_fullJet_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicPlaneJet.unscaledFinitePoisson_fullJet_periodic

end AxiomCheck
