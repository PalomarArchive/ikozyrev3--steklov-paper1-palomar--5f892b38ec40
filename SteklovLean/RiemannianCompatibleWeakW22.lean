module

public import SteklovLean.RiemannianChartHessian

@[expose] public section

/-!
# Intrinsic metric-compatible weak W22 carrier

This is the public specialization of `ConnectionCompatibleWeakW22` to the
actual chart coefficients of the bundled intrinsic Levi--Civita connection.
Its signature contains no immersion.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCompatibleWeakW22

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (A : WeakW22Atlas (M := M) I)

/-- Raw representatives satisfying the Levi--Civita connection equation of
the installed intrinsic metric. -/
abbrev CompatibleWeakW22 :=
  ConnectionCompatibleWeakW22.CompatibleWeakW22 I b
    (RiemannianChartHessian.coefficients I) A mu rho delta hE

/-- The inherited invariant weak trace on the intrinsic metric-compatible
carrier. -/
def traceToW02 : CompatibleWeakW22 I mu b rho delta hE A →L[ℝ]
    W02 I mu b rho (delta + 2) :=
  ConnectionCompatibleWeakW22.compatibleTraceToW02 I b
    (RiemannianChartHessian.coefficients I) A mu rho delta hE

theorem norm_traceToW02_le (u : CompatibleWeakW22 I mu b rho delta hE A) :
    ‖traceToW02 I mu b rho delta hE A u‖ ≤ Real.sqrt 2 * ‖u‖ :=
  ConnectionCompatibleWeakW22.norm_compatibleTraceToW02_le I b
    (RiemannianChartHessian.coefficients I) A mu rho delta hE u

/-- The intrinsic weak Laplacian on the completed metric-compatible W22
space.  It is the continuous extension of the trace of the stored covariant
Hessian. -/
noncomputable def laplacian :
    UniformSpace.Completion (CompatibleWeakW22 I mu b rho delta hE A) →L[ℝ]
      W02 I mu b rho (delta + 2) :=
  (traceToW02 I mu b rho delta hE A).fromCompletion

/-- On an embedded compatible representative, the completed intrinsic
Laplacian is exactly the original trace-Hessian map. -/
theorem laplacian_coe (u : CompatibleWeakW22 I mu b rho delta hE A) :
    laplacian I mu b rho delta hE A
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I mu b rho delta hE A)) =
      traceToW02 I mu b rho delta hE A u :=
  ContinuousLinearMap.fromCompletion_apply_coe
    (traceToW02 I mu b rho delta hE A) u

/-- The completed intrinsic Laplacian retains the surface-dimensional
trace bound. -/
theorem norm_laplacian_le
    (u : UniformSpace.Completion
      (CompatibleWeakW22 I mu b rho delta hE A)) :
    ‖laplacian I mu b rho delta hE A u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (laplacian I mu b rho delta hE A).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih u =>
    simpa only [laplacian_coe, UniformSpace.Completion.norm_coe] using
      norm_traceToW02_le I mu b rho delta hE A u

/-- Canonical raw slots made from a scalar, its intrinsic differential and a
covariant Hessian field, using the intrinsic metric Christoffel correction. -/
def rawFromFields (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    WeakW22Raw I A :=
  ConnectionCompatibleWeakW22.rawFromFields I b
    (RiemannianChartHessian.coefficients I) A f G Q

@[simp] theorem rawFromFields_fn (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    (rawFromFields I b A f G Q).fn = f := rfl

/-- The canonical raw slots satisfy the intrinsic Levi--Civita connection
equation on every selected weak chart. -/
theorem rawFromFields_hasMetricHessian (nu : Measure M) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) nu A
      (rawFromFields I b A f G Q) :=
  ConnectionCompatibleWeakW22.rawFromFields_hasConnectionHessian I b
    (RiemannianChartHessian.coefficients I) nu A f G Q

end SteklovLean.RiemannianCompatibleWeakW22

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleWeakW22.traceToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakW22.traceToW02

/-- info: 'SteklovLean.RiemannianCompatibleWeakW22.laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakW22.laplacian

/-- info: 'SteklovLean.RiemannianCompatibleWeakW22.laplacian_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakW22.laplacian_coe

/-- info: 'SteklovLean.RiemannianCompatibleWeakW22.norm_laplacian_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakW22.norm_laplacian_le

/-- info: 'SteklovLean.RiemannianCompatibleWeakW22.rawFromFields_hasMetricHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakW22.rawFromFields_hasMetricHessian

end AxiomCheck
