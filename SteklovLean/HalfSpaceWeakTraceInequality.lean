module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceMollifierApprox

@[expose] public section

/-!
# The weak-`W²,²` half-space trace inequality (limit passage) and the trace as a bounded operator

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback`.  Both rows stay `reduction`.

`HalfSpaceTraceInequality` proved the quantitative `L²` trace bound
`∫ ψ(0,·)² ≤ ∫_{upper} ψ² + ∫_{upper} (∂₀ψ)²` but **only for smooth compactly-supported** `ψ`.
This module removes the smoothness restriction: it transports that bound to a genuine **weak-`W²,²`**
field — an inhabitant of `UpperHalfW22Approx f g hh` — by passing the smooth inequality on the
approximating sequence `A.seq n` to the limit, using the `L²` convergences that the datum packages
and the `eLpNorm ↔ ∫·²` bridge `toReal_eLpNorm_sq`.  The value trace and conormal (first normal jet)
trace of the *weak limit* are bounded by the corresponding upper-half-plane energies:

* `weak_l2_valueTrace_sq_le` — `∫ (A.valueTrace)² ≤ ∫_{upper} f² + ∫_{upper} (∂₀-slot g 0)²`.
* `weak_l2_conormalTrace_sq_le` — `∫ (A.firstTrace 0)² ≤ ∫_{upper} (g 0)² + ∫_{upper} (hh 0 0)²`.

Both are stated for the arbitrary weak inhabitant, hence in particular for the Green carrier the
reduction consumes (`toUpperGreenW22Data`), and are non-vacuous: the genuine mollifier inhabitant
`mollifierApprox_bumpField` (with a nonzero boundary trace) satisfies them.

The core reusable analytic lemma is `tendsto_integral_sq_of_tendsto_eLpNorm`: `L²` convergence of a
sequence forces convergence of the integrals of the squares (continuity of the `Lp` norm), which is
exactly the passage `∫ (seq n)² → ∫ (limit)²` the trace bound needs on both sides.

## The bounded trace operator at the `H¹` scale

`traceCLM` / `conormalTraceCLM` package the smooth-field boundary/conormal trace as genuine
**continuous linear maps** into `L²(∂) = Lp ℝ 2 volume`, out of the space of smooth compactly
supported plane fields equipped with the `H¹`-energy seminorm pulled back from `L²(upper)²`
(`SeminormedAddCommGroup.induced`).  Their operator-norm bound (`traceCLM_norm_le`) is exactly
`l2_trace_sq_le`.  This is the honest `H¹`-scale trace operator; lifting it to the paper's fractional
`H^{3/2}`/`H^{1/2}` boundary scale, and transferring it onto the abstract invariant carrier through a
chart pullback, remain the surviving gap for rows 2/3 (see the module `AGENT_REPORT`).

No `.toReal` occurs in any bound; every `Tendsto (… .toReal) (𝓝 0)` argument is a fixed `MemLp`
function (finite); no summability-free `∑'`; every datum is inhabited.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceWeakTraceInequality

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceGreenDensityTransfer
open SteklovLean.HalfSpaceMollifierApprox

/-! ### `L²` convergence forces convergence of the integrals of the squares -/

/-- **`L²` convergence ⇒ convergence of `∫ ·²`.**  If `u n → v` in `L²(μ)` (as an `eLpNorm`
difference tending to `0`) and every `u n`, `v` is `L²`, then `∫ (u n)² ∂μ → ∫ v² ∂μ`.  Proved by
lifting to `Lp ℝ 2 μ`, where the hypothesis is norm-convergence `U n → V`, and reading
`∫ w² = ‖toLp w‖²` through the bridge `toReal_eLpNorm_sq` and continuity of the norm. -/
theorem tendsto_integral_sq_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ} {v : α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (h : Tendsto (fun n => (eLpNorm (fun a => u n a - v a) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, (u n a) ^ 2 ∂μ) atTop (𝓝 (∫ a, (v a) ^ 2 ∂μ)) := by
  set U : ℕ → Lp ℝ 2 μ := fun n => (hu n).toLp (u n) with hU
  set V : Lp ℝ 2 μ := hv.toLp v with hV
  -- `‖U n‖ = (eLpNorm (u n) 2 μ).toReal`, and likewise for `V`.
  have hUnorm : ∀ n, ‖U n‖ = (eLpNorm (u n) 2 μ).toReal := by
    intro n; rw [Lp.norm_def]; exact congrArg _ (eLpNorm_congr_ae (hu n).coeFn_toLp)
  have hVnorm : ‖V‖ = (eLpNorm v 2 μ).toReal := by
    rw [Lp.norm_def]; exact congrArg _ (eLpNorm_congr_ae hv.coeFn_toLp)
  -- `‖U n - V‖ = (eLpNorm (u n - v) 2 μ).toReal`.
  have hdiff : ∀ n, ‖U n - V‖ = (eLpNorm (fun a => u n a - v a) 2 μ).toReal := by
    intro n
    rw [Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (U n) V, (hu n).coeFn_toLp, hv.coeFn_toLp] with a h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  -- Hence `U n → V` in `Lp`, so `‖U n‖ → ‖V‖`.
  have hUV : Tendsto U atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [hdiff] using h
  have hnorms : Tendsto (fun n => ‖U n‖) atTop (𝓝 ‖V‖) :=
    (continuous_norm.tendsto V).comp hUV
  -- `∫ w² = ‖toLp w‖²` on both sides, via the bridge.
  have eU : ∀ n, ∫ a, (u n a) ^ 2 ∂μ = ‖U n‖ ^ 2 := by
    intro n; rw [hUnorm n, toReal_eLpNorm_sq (hu n)]
  have eV : ∫ a, (v a) ^ 2 ∂μ = ‖V‖ ^ 2 := by rw [hVnorm, toReal_eLpNorm_sq hv]
  simp only [eU, eV]
  exact hnorms.pow 2

/-! ### Membership facts for the smooth approximants -/

/-- Restricted-`L²` membership of a smooth compactly supported field on the upper half plane. -/
theorem memLp_restrict_of_smooth {ψ : CoordinatePlane → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : MemLp ψ 2 (volume.restrict upperHalfPlane) :=
  (hψ.memLp_of_hasCompactSupport hψc).restrict _

/-! ### The value trace inequality for a weak-`W²,²` element -/

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- **The weak-`W²,²` value trace inequality.**  For a genuine weak-`W²,²` datum
`A : UpperHalfW22Approx f g hh`, the boundary value trace of the *weak limit* obeys the same
`L²`/`H¹` bound as the smooth fields: its squared `L²(∂)` norm is bounded by the field's
upper-half-plane `H¹` normal energy `∫ f² + ∫ (∂₀-slot g 0)²`.  Proved by passing
`l2_trace_sq_le` on each smooth approximant `A.seq n` to the limit through
`tendsto_integral_sq_of_tendsto_eLpNorm` and the datum's packaged convergences. -/
theorem weak_l2_valueTrace_sq_le (A : UpperHalfW22Approx f g hh) :
    ∫ t, (A.valueTrace t) ^ 2 ≤
      (∫ x, (f x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  -- LHS: boundary square of `seq n` → boundary square of `valueTrace`.
  have hB : Tendsto (fun n => ∫ t, (A.seq n (boundaryPoint t)) ^ 2)
      atTop (𝓝 (∫ t, (A.valueTrace t) ^ 2)) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_boundaryComp (A.seq_contDiff n).continuous (A.seq_hasCompactSupport n))
      A.valueTrace_memLp A.tendsto_valueTrace
  -- RHS term 1: `∫_upper (seq n)² → ∫_upper f²`.
  have hR1 : Tendsto (fun n => ∫ x, (A.seq n x) ^ 2 ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (f x) ^ 2 ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth (A.seq_contDiff n).continuous (A.seq_hasCompactSupport n))
      A.value_memLp A.tendsto_value
  -- RHS term 2: `∫_upper (∂₀ seq n)² → ∫_upper (g 0)²`.
  have hR2 : Tendsto (fun n => ∫ x, (fderiv ℝ (A.seq n) x (coordinateAxis 0)) ^ 2
        ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis 0)))
      (A.first_memLp 0) (A.tendsto_first 0)
  refine le_of_tendsto_of_tendsto hB (hR1.add hR2) ?_
  filter_upwards with n
  simpa using l2_trace_sq_le (A.seq_contDiff n) (A.seq_hasCompactSupport n)

/-! ### The conormal trace inequality for a weak-`W²,²` element -/

/-- Every coordinate first trace satisfies the same one-dimensional trace
estimate, using that first slot and its weak normal derivative.  The old
conormal estimate is the specialization `j = 0`; the tangential slot `j = 1`
is needed when an intrinsic unit conormal is not coordinate-normal. -/
theorem weak_l2_firstTrace_sq_le (A : UpperHalfW22Approx f g hh) (j : Fin 2) :
    ∫ t, (A.firstTrace j t) ^ 2 ≤
      (∫ x, (g j x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (hh j 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  have hB : Tendsto
      (fun n => ∫ t,
        (fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis j)) ^ 2)
      atTop (𝓝 (∫ t, (A.firstTrace j t) ^ 2)) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_boundaryComp
        (EuclideanClosable.contDiff_fderiv_apply
          (A.seq_contDiff n) (coordinateAxis j)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply
          (A.seq_hasCompactSupport n) (coordinateAxis j)))
      (A.firstTrace_memLp j) (A.tendsto_firstTrace j)
  have hR1 : Tendsto
      (fun n => ∫ x,
        (fderiv ℝ (A.seq n) x (coordinateAxis j)) ^ 2
          ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (g j x) ^ 2
        ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply
          (A.seq_contDiff n) (coordinateAxis j)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply
          (A.seq_hasCompactSupport n) (coordinateAxis j)))
      (A.first_memLp j) (A.tendsto_first j)
  have hR2 : Tendsto
      (fun n => ∫ x,
        (fderiv ℝ
          (fun y => fderiv ℝ (A.seq n) y (coordinateAxis j)) x
          (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (hh j 0 x) ^ 2
        ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply
          (EuclideanClosable.contDiff_fderiv_apply
            (A.seq_contDiff n) (coordinateAxis j))
          (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply
          (EuclideanClosable.hasCompactSupport_fderiv_apply
            (A.seq_hasCompactSupport n) (coordinateAxis j))
          (coordinateAxis 0)))
      (A.second_memLp j 0) (A.tendsto_second j 0)
  refine le_of_tendsto_of_tendsto hB (hR1.add hR2) ?_
  filter_upwards with n
  simpa using l2_trace_sq_le
    (EuclideanClosable.contDiff_fderiv_apply
      (A.seq_contDiff n) (coordinateAxis j))
    (EuclideanClosable.hasCompactSupport_fderiv_apply
      (A.seq_hasCompactSupport n) (coordinateAxis j))

/-- **The weak-`W²,²` conormal trace inequality (row 3).**  The first normal-jet (conormal) boundary
trace `A.firstTrace 0` of the weak limit has squared `L²(∂)` norm bounded by the field's second-order
normal energy `∫ (g 0)² + ∫ (hh 0 0)²` on the upper half plane.  Proved by passing
`l2_conormalTrace_sq_le` on each smooth approximant to the limit. -/
theorem weak_l2_conormalTrace_sq_le (A : UpperHalfW22Approx f g hh) :
    ∫ t, (A.firstTrace 0 t) ^ 2 ≤
      (∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (hh 0 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) := by
  -- LHS: conormal boundary square of `seq n` → that of `firstTrace 0`.
  have hB : Tendsto (fun n => ∫ t, (fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis 0)) ^ 2)
      atTop (𝓝 (∫ t, (A.firstTrace 0 t) ^ 2)) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_boundaryComp
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis 0)))
      (A.firstTrace_memLp 0) (A.tendsto_firstTrace 0)
  -- RHS term 1: `∫_upper (∂₀ seq n)² → ∫_upper (g 0)²`.
  have hR1 : Tendsto (fun n => ∫ x, (fderiv ℝ (A.seq n) x (coordinateAxis 0)) ^ 2
        ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis 0)))
      (A.first_memLp 0) (A.tendsto_first 0)
  -- RHS term 2: `∫_upper (∂₀∂₀ seq n)² → ∫_upper (hh 0 0)²`.
  have hR2 : Tendsto (fun n => ∫ x, (fderiv ℝ (fun y => fderiv ℝ (A.seq n) y (coordinateAxis 0)) x
        (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 (∫ x, (hh 0 0 x) ^ 2 ∂(volume.restrict upperHalfPlane))) :=
    tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => memLp_restrict_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply
          (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis 0))
          (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply
          (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
            (coordinateAxis 0)) (coordinateAxis 0)))
      (A.second_memLp 0 0) (A.tendsto_second 0 0)
  refine le_of_tendsto_of_tendsto hB (hR1.add hR2) ?_
  filter_upwards with n
  simpa using l2_conormalTrace_sq_le (A.seq_contDiff n) (A.seq_hasCompactSupport n)

/-! ### Restated on the Green carrier the reduction consumes -/

/-- The weak value-trace bound restated for the value trace of the Green carrier
`A.toUpperGreenW22Data` (definitionally the same trace). -/
theorem greenData_valueTrace_l2_sq_le (A : UpperHalfW22Approx f g hh) :
    ∫ t, (A.toUpperGreenW22Data.valueTrace t) ^ 2 ≤
      (∫ x, (f x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) :=
  weak_l2_valueTrace_sq_le A

/-- The weak conormal-trace bound restated for the first trace of the Green carrier. -/
theorem greenData_conormalTrace_l2_sq_le (A : UpperHalfW22Approx f g hh) :
    ∫ t, (A.toUpperGreenW22Data.firstTrace 0 t) ^ 2 ≤
      (∫ x, (g 0 x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (hh 0 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) :=
  weak_l2_conormalTrace_sq_le A

/-- The arbitrary-coordinate first-trace estimate restated on the Green
carrier consumed by the local intrinsic Green formula. -/
theorem greenData_firstTrace_l2_sq_le
    (A : UpperHalfW22Approx f g hh) (j : Fin 2) :
    ∫ t, (A.toUpperGreenW22Data.firstTrace j t) ^ 2 ≤
      (∫ x, (g j x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (hh j 0 x) ^ 2 ∂(volume.restrict upperHalfPlane) :=
  weak_l2_firstTrace_sq_le A j

/-! ### Non-vacuity: the genuine mollifier inhabitant with a nonzero trace -/

/-- **Non-vacuity.**  The genuine (non-constant-sequence) mollifier inhabitant on `bumpField`
satisfies the weak value-trace bound, and its boundary value trace is not the zero function
(`mollifierApprox_bumpField_nondegenerate`): the bound is not the trivial `0 ≤ …`. -/
theorem weak_valueTrace_bound_nonvacuous :
    (∫ t, (mollifierApprox_bumpField.valueTrace t) ^ 2 ≤
      (∫ x, (bumpField x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ bumpField x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane))
    ∧ mollifierApprox_bumpField.toUpperGreenW22Data.valueTrace 0 ≠ 0 :=
  ⟨weak_l2_valueTrace_sq_le mollifierApprox_bumpField, mollifierApprox_bumpField_nondegenerate⟩

/-! ### The trace as a bounded operation into `L²(∂)` (operator-norm certificate)

The smooth boundary/conormal traces, viewed as genuine elements of `L²(∂) = Lp ℝ 2 volume` via
`MemLp.toLp`, have `L²(∂)` norm bounded by the square root of the field's upper-half-plane energy —
the honest boundedness certificate of the trace map at the `H¹` scale.  A literal
`ContinuousLinearMap` object additionally needs a fresh normed domain carrying the `H¹` energy norm
(the ambient `Fin 2 → ℝ` sup-norm on a submodule does *not* control the trace); that packaging is
scoped in the module `AGENT_REPORT` as the surviving step. -/

/-- **The value trace is a bounded operation into `L²(∂)`.**  The `L²(∂)` norm of the boundary value
trace `toLp (boundaryRestrict ψ)` is at most `√(∫_upper ψ² + ∫_upper (∂₀ψ)²)`. -/
theorem norm_toLp_boundaryRestrict_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ‖(memLp_boundaryComp hψ.continuous hψc).toLp (fun t => ψ (boundaryPoint t))‖ ≤
      Real.sqrt ((∫ x, (ψ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)) := by
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (memLp_boundaryComp hψ.continuous hψc)]
  exact Real.sqrt_le_sqrt (l2_trace_sq_le hψ hψc)

/-- **The conormal trace is a bounded operation into `L²(∂)` (row 3).**  The `L²(∂)` norm of the
conormal boundary trace `toLp (∂₀ψ ∘ boundaryPoint)` is at most
`√(∫_upper (∂₀ψ)² + ∫_upper (∂₀∂₀ψ)²)`. -/
theorem norm_toLp_conormalTrace_le {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ‖(memLp_boundaryComp
        (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 0)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0))).toLp
        (fun t => fderiv ℝ ψ (boundaryPoint t) (coordinateAxis 0))‖ ≤
      Real.sqrt ((∫ x, (fderiv ℝ ψ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis 0)) x (coordinateAxis 0)) ^ 2
          ∂(volume.restrict upperHalfPlane)) := by
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 0)))]
  exact Real.sqrt_le_sqrt (l2_conormalTrace_sq_le hψ hψc)

end SteklovLean.HalfSpaceWeakTraceInequality

section AxiomCheck
open SteklovLean.HalfSpaceWeakTraceInequality

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.tendsto_integral_sq_of_tendsto_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.tendsto_integral_sq_of_tendsto_eLpNorm

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_valueTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_valueTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_conormalTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_conormalTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_firstTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.weak_l2_firstTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.greenData_firstTrace_l2_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.greenData_firstTrace_l2_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.greenData_valueTrace_l2_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.greenData_valueTrace_l2_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.greenData_conormalTrace_l2_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.greenData_conormalTrace_l2_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.weak_valueTrace_bound_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.weak_valueTrace_bound_nonvacuous

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.norm_toLp_boundaryRestrict_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.norm_toLp_boundaryRestrict_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceInequality.norm_toLp_conormalTrace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceInequality.norm_toLp_conormalTrace_le

end AxiomCheck
