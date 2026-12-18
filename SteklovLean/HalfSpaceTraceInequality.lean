module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceSmoothGreenWitness

@[expose] public section

/-!
# The half-space `L²` trace inequality (the quantitative trace norm bound)

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback`.  Both rows stay `reduction`.

What was already present in the tree was the half-space Gauss–Green theorem
(`HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_normal`) and the non-degenerate Green
carrier `smoothUpperGreenW22Data` — i.e. the *boundary term* of the one-sided IBP identity together
with its pointwise boundary value.  What was **missing** was the other half of a genuine trace
primitive: the **quantitative trace norm bound** — the statement that the boundary value trace is a
*bounded* operation, its `L²` boundary norm controlled by the field's Dirichlet energy.  Without such
a bound the boundary value is only a pointwise restriction, not a continuous trace map into a Sobolev
boundary scale.

This module supplies exactly that bound, at the `L²`/`H¹` level, honestly and non-vacuously:

* `l2_trace_sq_le` — for every smooth compactly-supported `ψ` on the plane, the squared `L²` norm of
  its boundary trace `t ↦ ψ (0, t)` is bounded by the upper-half-plane `H¹` Dirichlet energy of `ψ`:
  `∫ t, ψ(0,t)² ≤ ∫_{x₀≥0} ψ² + ∫_{x₀≥0} (∂₀ψ)²`.
  This is the honest half-space trace inequality, proved from the one-sided Green identity
  `green_of_smooth` applied to the pair `(ψ, ψ)` (giving `∫ ψ(0,·)² = -2∫ ψ ∂₀ψ`) followed by the
  elementary pointwise estimate `-2ab ≤ a² + b²`.  No reflection, no assumption, no sqrt/Cauchy–
  Schwarz slack — the constant is `1`.
* `boundaryRestrict` — the genuine **linear** boundary-restriction map
  `(CoordinatePlane → ℝ) →ₗ[ℝ] (ℝ → ℝ)`, `f ↦ (t ↦ f (0,t))`, of which `l2_trace_sq_le` is the norm
  bound on the smooth compactly-supported (hence `H¹`-controlled) elements.
* `l2_conormalTrace_sq_le` — the **conormal** analogue for row 3: applying the same inequality to the
  normal derivative field `∂₀ψ` bounds the squared `L²` norm of the conormal boundary trace
  `t ↦ ∂₀ψ (0,t)` by the field's second-order normal energy
  `∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²`.
* `smoothUpperGreenW22Data_valueTrace_l2_sq_le` — the same `L²` bound stated for the value trace of
  the existing non-degenerate Green carrier `smoothUpperGreenW22Data`, tying the new norm bound to
  the carrier the reduction consumes.

## The honest residual (what this narrows the rows-2/3 gap to)

This is the trace bound at the **integer** boundary scale (`L²` trace ← `H¹`/`H²` field).  The paper's
trace lands in the **fractional** scale (`H^{3/2}` for the Dirichlet trace, `H^{1/2}` for the
conormal).  Lifting this integer-scale bound to the fractional scale (the sharp trace theorem
`H² → H^{3/2}`, `H¹ → H^{1/2}`), and transferring it from the smooth-compactly-supported class to a
weak-`W²,²` element of the abstract carrier, remain the surviving gap for rows 2/3.  No inhabitant of
`InvariantCollarGreenPullback` is built here; in particular nothing is offered on the degenerate zero
datum.
-/

open MeasureTheory Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceTraceInequality

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness

/-- **The half-space `L²` trace inequality.**  For a smooth compactly-supported field `ψ` on the
plane, the squared `L²` norm of its boundary trace `t ↦ ψ (0,t)` is bounded by the upper-half-plane
`H¹` Dirichlet energy of `ψ` (with constant `1`):
`∫ t, ψ(0,t)² ≤ ∫_{x₀≥0} ψ² + ∫_{x₀≥0} (∂₀ψ)²`.

Proof: the one-sided Green identity `green_of_smooth` with test `φ = ψ` and direction `i = 0` gives
`∫ ψ ∂₀ψ = -(∫ t, ψ(0,t)²) - ∫ ∂₀ψ · ψ`, i.e. `∫ t, ψ(0,t)² = -2 ∫ ψ ∂₀ψ`; the pointwise Young
estimate `-2ab ≤ a² + b²` (from `(a+b)² ≥ 0`) then bounds the integrand. -/
theorem l2_trace_sq_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ t, (ψ (boundaryPoint t)) ^ 2 ≤
      (∫ x, (ψ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  simp only [pow_two]
  -- Continuity / compact support of the field and its normal derivative.
  have hcont_ψ : Continuous ψ := hψ.continuous
  have hcont_d : Continuous (fun x => fderiv ℝ ψ x (coordinateAxis 0)) :=
    (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 0)).continuous
  have hcs_d : HasCompactSupport (fun x => fderiv ℝ ψ x (coordinateAxis 0)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0)
  -- Integrability of the three relevant quadratic densities on the upper half plane.
  have hint_ψ2 : Integrable (fun x => ψ x * ψ x) (volume.restrict upperHalfPlane) :=
    ((hcont_ψ.mul hcont_ψ).integrable_of_hasCompactSupport
      hψc.mul_right).mono_measure Measure.restrict_le_self
  have hint_d2 : Integrable
      (fun x => fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0))
      (volume.restrict upperHalfPlane) :=
    ((hcont_d.mul hcont_d).integrable_of_hasCompactSupport
      hcs_d.mul_right).mono_measure Measure.restrict_le_self
  have hint_ψd : Integrable (fun x => ψ x * fderiv ℝ ψ x (coordinateAxis 0))
      (volume.restrict upperHalfPlane) :=
    ((hcont_ψ.mul hcont_d).integrable_of_hasCompactSupport
      hψc.mul_right).mono_measure Measure.restrict_le_self
  -- The one-sided Green identity with test φ = ψ, direction 0.
  have hg := green_of_smooth hψ hψc (0 : Fin 2) hψ hψc
  simp only [reduceIte] at hg
  -- Commute the interior product so both copies match.
  have hAA' : (∫ x, fderiv ℝ ψ x (coordinateAxis 0) * ψ x ∂(volume.restrict upperHalfPlane))
      = ∫ x, ψ x * fderiv ℝ ψ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) :=
    integral_congr_ae (.of_forall fun x => mul_comm _ _)
  rw [hAA'] at hg
  -- Hence the boundary square equals `-2 ∫ ψ ∂₀ψ`.
  have hB : (∫ t, ψ (boundaryPoint t) * ψ (boundaryPoint t))
      = -2 * ∫ x, ψ x * fderiv ℝ ψ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) := by
    linarith [hg]
  -- Pointwise Young estimate, integrated.
  have hmono : ∫ x, (-2 : ℝ) * (ψ x * fderiv ℝ ψ x (coordinateAxis 0))
        ∂(volume.restrict upperHalfPlane)
      ≤ ∫ x, ψ x * ψ x
          + fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
        ∂(volume.restrict upperHalfPlane) := by
    refine integral_mono (hint_ψd.const_mul _) (hint_ψ2.add hint_d2) ?_
    intro x
    nlinarith [sq_nonneg (ψ x + fderiv ℝ ψ x (coordinateAxis 0))]
  have hsplit : (∫ x, ψ x * ψ x
          + fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
        ∂(volume.restrict upperHalfPlane))
      = (∫ x, ψ x * ψ x ∂(volume.restrict upperHalfPlane))
        + ∫ x, fderiv ℝ ψ x (coordinateAxis 0) * fderiv ℝ ψ x (coordinateAxis 0)
          ∂(volume.restrict upperHalfPlane) :=
    integral_add hint_ψ2 hint_d2
  rw [hB, ← integral_const_mul]
  exact le_trans hmono (le_of_eq hsplit)

/-- The genuine **linear** boundary-restriction map `f ↦ (t ↦ f (0,t))` on plane fields.  Its
linearity is exact and unconditional; `l2_trace_sq_le` is its `L²` operator-norm bound on the
`H¹`-controlled (smooth compactly-supported) elements. -/
def boundaryRestrict : (CoordinatePlane → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := fun t => f (boundaryPoint t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem boundaryRestrict_apply (f : CoordinatePlane → ℝ) (t : ℝ) :
    boundaryRestrict f t = f (boundaryPoint t) := rfl

/-- The trace inequality restated through the linear boundary-restriction map. -/
theorem l2_boundaryRestrict_sq_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ t, (boundaryRestrict ψ t) ^ 2 ≤
      (∫ x, (ψ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  simpa only [boundaryRestrict_apply] using l2_trace_sq_le hψ hψc

/-- **The conormal `L²` trace inequality (row 3).**  Applying the trace inequality to the normal
derivative field `∂₀ψ` bounds the squared `L²` norm of the *conormal* boundary trace
`t ↦ ∂₀ψ (0,t)` by the field's second-order normal energy
`∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²` on the upper half plane.  This is the honest conormal-trace boundedness at
the integer scale, the row-3 companion of `l2_trace_sq_le`. -/
theorem l2_conormalTrace_sq_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ t, (fderiv ℝ ψ (boundaryPoint t) (coordinateAxis 0)) ^ 2 ≤
      (∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis 0)) x (coordinateAxis 0)) ^ 2
          ∂(volume.restrict upperHalfPlane) :=
  l2_trace_sq_le (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 0))
    (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0))

/-- The `L²` trace bound written for the value trace of the existing non-degenerate Green carrier
`smoothUpperGreenW22Data`, tying the quantitative norm bound to the carrier the reduction consumes. -/
theorem smoothUpperGreenW22Data_valueTrace_l2_sq_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ t, ((smoothUpperGreenW22Data hψ hψc).valueTrace t) ^ 2 ≤
      (∫ x, (ψ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  simpa only [smoothUpperGreenW22Data_valueTrace] using l2_trace_sq_le hψ hψc

end SteklovLean.HalfSpaceTraceInequality

section AxiomCheck
open SteklovLean.HalfSpaceTraceInequality

/-- info: 'SteklovLean.HalfSpaceTraceInequality.l2_trace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.l2_trace_sq_le

/-- info: 'SteklovLean.HalfSpaceTraceInequality.boundaryRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.boundaryRestrict

/-- info: 'SteklovLean.HalfSpaceTraceInequality.boundaryRestrict_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.boundaryRestrict_apply

/-- info: 'SteklovLean.HalfSpaceTraceInequality.l2_boundaryRestrict_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.l2_boundaryRestrict_sq_le

/-- info: 'SteklovLean.HalfSpaceTraceInequality.l2_conormalTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.l2_conormalTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceTraceInequality.smoothUpperGreenW22Data_valueTrace_l2_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceInequality.smoothUpperGreenW22Data_valueTrace_l2_sq_le

end AxiomCheck
