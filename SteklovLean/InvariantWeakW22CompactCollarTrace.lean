module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InvariantWeakW22CollarRestriction
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# Compact-collar trace on the invariant weak W²,² completion

This file constructs a genuine bounded trace into the repository's concrete real Fourier
`H^(3/2)` boundary carrier.  The only geometric seam is local: a linear restriction to a compact
collar, bounded by the invariant graph seminorm, and the local collar trace operator.  No global
Paper 1 trace, global trace estimate, or equality with `Paper1AnalyticInput.tr` is assumed.

The real Fourier carrier is complete because `BoundaryFourierCompleteness` proves that the
conjugate-symmetry equations cut out a closed real subspace of the ambient weighted `L²` space.

The graph estimate automatically kills the zero-seminorm kernel.  Consequently Mathlib's
completion extension produces a trace on `InvariantWeakW22Completion` with no separate kernel
annihilation premise.
-/

open Bundle Manifold MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.InvariantWeakW22CompactCollarTrace

set_option maxHeartbeats 800000

open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakW22CollarRestriction
open SteklovLean.GenuineWeakW22
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

/-- The precisely local input still missing from the general manifold library.

`restriction` is a compact-collar chart/restriction map.  Its bound compares only the collar norm
with the already constructed invariant graph seminorm.  `localTrace` is the compact-collar trace
theorem into the chosen boundary target.  Their composite is not supplied. -/
structure LocalCompactCollarTraceData (X Collar B : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Collar] [NormedSpace ℝ Collar]
    [NormedAddCommGroup B] [NormedSpace ℝ B] where
  restriction : X →ₗ[ℝ] Collar
  restrictionConstant : ℝ
  restrictionConstant_nonneg : 0 ≤ restrictionConstant
  restriction_bound : ∀ u, ‖restriction u‖ ≤ restrictionConstant * ‖u‖
  localTrace : Collar →L[ℝ] B

namespace LocalCompactCollarTraceData

variable {X Collar B : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Collar] [NormedSpace ℝ Collar]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Algebraic trace on the raw carrier, obtained by actual composition through the collar. -/
def rawTraceLinear (P : LocalCompactCollarTraceData X Collar B) : X →ₗ[ℝ] B :=
  P.localTrace.toLinearMap.comp P.restriction

/-- The local collar estimate implies the global graph-seminorm estimate for the constructed
raw trace.  The global estimate is a conclusion, not a field of the input. -/
theorem norm_rawTraceLinear_le (P : LocalCompactCollarTraceData X Collar B) (u : X) :
    ‖P.rawTraceLinear u‖ ≤
      (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ := by
  calc
    ‖P.rawTraceLinear u‖ = ‖P.localTrace (P.restriction u)‖ := rfl
    _ ≤ ‖P.localTrace‖ * ‖P.restriction u‖ := P.localTrace.le_opNorm _
    _ ≤ ‖P.localTrace‖ * (P.restrictionConstant * ‖u‖) :=
      mul_le_mul_of_nonneg_left (P.restriction_bound u) (norm_nonneg _)
    _ = (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ := by ring

/-- The constructed raw trace is continuous for the graph seminorm. -/
noncomputable def rawTrace (P : LocalCompactCollarTraceData X Collar B) : X →L[ℝ] B :=
  P.rawTraceLinear.mkContinuous (‖P.localTrace‖ * P.restrictionConstant)
    P.norm_rawTraceLinear_le

@[simp] theorem rawTrace_apply (P : LocalCompactCollarTraceData X Collar B) (u : X) :
    P.rawTrace u = P.localTrace (P.restriction u) := rfl

/-- Kernel annihilation is forced by the proved graph bound; it is not an extra premise. -/
theorem rawTrace_eq_zero_of_norm_eq_zero (P : LocalCompactCollarTraceData X Collar B)
    {u : X} (hu : ‖u‖ = 0) : P.rawTrace u = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · calc
      ‖P.rawTrace u‖ ≤ (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ :=
        P.norm_rawTraceLinear_le u
      _ = 0 := by rw [hu, mul_zero]
  · exact norm_nonneg _

/-- The trace extends canonically to the separated uniform completion. -/
noncomputable def completedTrace [CompleteSpace B]
    (P : LocalCompactCollarTraceData X Collar B) :
    UniformSpace.Completion X →L[ℝ] B :=
  P.rawTrace.fromCompletion

/-- The completed trace agrees with the compact-collar trace on every raw representative. -/
@[simp] theorem completedTrace_coe [CompleteSpace B]
    (P : LocalCompactCollarTraceData X Collar B) (u : X) :
    P.completedTrace (u : UniformSpace.Completion X) =
      P.localTrace (P.restriction u) := by
  rw [completedTrace, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- The same explicit norm bound persists on the completion. -/
theorem norm_completedTrace_le [CompleteSpace B]
    (P : LocalCompactCollarTraceData X Collar B)
    (u : UniformSpace.Completion X) :
    ‖P.completedTrace u‖ ≤
      (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_le P.completedTrace.continuous.norm
        (continuous_const.mul continuous_norm)
  | ih u =>
      rw [completedTrace_coe, UniformSpace.Completion.norm_coe]
      calc
        ‖P.localTrace (P.restriction u)‖ ≤
            ‖P.localTrace‖ * ‖P.restriction u‖ := P.localTrace.le_opNorm _
        _ ≤ ‖P.localTrace‖ * (P.restrictionConstant * ‖u‖) :=
          mul_le_mul_of_nonneg_left (P.restriction_bound u) (norm_nonneg _)
        _ = (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ := by ring

end LocalCompactCollarTraceData

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {κ Collar : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
  [SeminormedAddCommGroup Collar] [NormedSpace ℝ Collar]

/-- The compact-collar input specialized to the actual invariant weak carrier and the concrete
real Fourier `H^(3/2)` space on a finite family of circles. -/
abbrev InvariantActualBoundaryTraceData
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :=
  LocalCompactCollarTraceData
    (InvariantWeakW22T I μ b rho δ hE A) Collar (B32 κ)

/-- The compact-collar restriction and its graph-seminorm bound are now constructed rather than
supplied.  The only remaining analytic input is the genuinely local trace operator on the
localized invariant collar carrier. -/
noncomputable def invariantActualBoundaryTraceDataOfCompactCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    (localTrace : InvariantCompactCollarT I μ b rho δ hE A C →L[ℝ] B32 κ) :
    InvariantActualBoundaryTraceData I μ b (κ := κ)
      (Collar := InvariantCompactCollarT I μ b rho δ hE A C) rho δ hE A where
  restriction := (invariantCompactCollarRestriction I μ b rho δ hE A C).toLinearMap
  restrictionConstant := 1
  restrictionConstant_nonneg := zero_le_one
  restriction_bound := fun u ↦ by
    change ‖invariantCompactCollarRestriction I μ b rho δ hE A C u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using
      norm_invariantCompactCollarRestriction_le I μ b rho δ hE A C u
  localTrace := localTrace

/-- The concrete boundary trace on the raw invariant carrier. -/
noncomputable def invariantRawTrace
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (P : InvariantActualBoundaryTraceData I μ b (κ := κ) (Collar := Collar) rho δ hE A) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] B32 κ :=
  P.rawTrace

/-- The concrete boundary trace on the separated invariant completion. -/
noncomputable def invariantCompletedTrace
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (P : InvariantActualBoundaryTraceData I μ b (κ := κ) (Collar := Collar) rho δ hE A) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ] B32 κ :=
  P.completedTrace

/-- Completed B32-valued trace obtained from an actual compact boundary neighbourhood and only a
local trace on its localized invariant carrier.  No global restriction map or bound is supplied. -/
noncomputable def invariantCompletedTraceOfCompactCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    (localTrace : InvariantCompactCollarT I μ b rho δ hE A C →L[ℝ] B32 κ) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ] B32 κ :=
  invariantCompletedTrace I μ b rho δ hE A
    (invariantActualBoundaryTraceDataOfCompactCollar I μ b rho δ hE A C localTrace)

/-- On a dense raw representative, the completed trace is literally the local collar trace of
the proved restriction. -/
@[simp] theorem invariantCompletedTraceOfCompactCollar_coe
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    (localTrace : InvariantCompactCollarT I μ b rho δ hE A C →L[ℝ] B32 κ)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantCompletedTraceOfCompactCollar I μ b rho δ hE A C localTrace
        (u : InvariantWeakW22Completion I μ b rho δ hE A) =
      localTrace (invariantCompactCollarRestriction I μ b rho δ hE A C u) := by
  exact LocalCompactCollarTraceData.completedTrace_coe
    (invariantActualBoundaryTraceDataOfCompactCollar I μ b rho δ hE A C localTrace) u

/-- The completed global trace has exactly the local trace operator norm as a bound, because the
constructed compact-collar restriction has norm at most one. -/
theorem norm_invariantCompletedTraceOfCompactCollar_le
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    (localTrace : InvariantCompactCollarT I μ b rho δ hE A C →L[ℝ] B32 κ)
    (u : InvariantWeakW22Completion I μ b rho δ hE A) :
    ‖invariantCompletedTraceOfCompactCollar I μ b rho δ hE A C localTrace u‖ ≤
      ‖localTrace‖ * ‖u‖ := by
  simpa only [invariantCompletedTraceOfCompactCollar, invariantCompletedTrace,
    invariantActualBoundaryTraceDataOfCompactCollar, mul_one] using
      LocalCompactCollarTraceData.norm_completedTrace_le
        (invariantActualBoundaryTraceDataOfCompactCollar I μ b rho δ hE A C localTrace) u

/-- Direct Paper-1-shaped endpoint for field 2 on the repaired invariant completion.  Its value on
the dense raw carrier is literally restriction to the compact collar followed by the local trace.
-/
theorem invariantCompletedTrace_coe
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (P : InvariantActualBoundaryTraceData I μ b (κ := κ) (Collar := Collar) rho δ hE A)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantCompletedTrace I μ b rho δ hE A P
        (u : InvariantWeakW22Completion I μ b rho δ hE A) =
      P.localTrace (P.restriction u) :=
  P.completedTrace_coe u

/-- The explicit collar constant and the local trace operator norm control the completed trace. -/
theorem norm_invariantCompletedTrace_le
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (P : InvariantActualBoundaryTraceData I μ b (κ := κ) (Collar := Collar) rho δ hE A)
    (u : InvariantWeakW22Completion I μ b rho δ hE A) :
    ‖invariantCompletedTrace I μ b rho δ hE A P u‖ ≤
      (‖P.localTrace‖ * P.restrictionConstant) * ‖u‖ :=
  P.norm_completedTrace_le u

end SteklovLean.InvariantWeakW22CompactCollarTrace

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22CompactCollarTrace.LocalCompactCollarTraceData.rawTrace_eq_zero_of_norm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactCollarTrace.LocalCompactCollarTraceData.rawTrace_eq_zero_of_norm_eq_zero

/-- info: 'SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTrace

/-- info: 'SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTrace_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTrace_coe

/-- info: 'SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar

/-- info: 'SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar_coe

end AxiomCheck
