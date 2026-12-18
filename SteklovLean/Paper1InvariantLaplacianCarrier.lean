module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.Paper1Input
public import SteklovLean.InvariantWeakLaplacian

@[expose] public section

/-!
# The invariant weak Laplacian as the exact Paper 1 Laplacian field

This module isolates field (1) of `Paper1AnalyticInput` and realizes it on the repository's
concrete invariant weak carrier.  The domain is the separated completion of the invariant weak
three-slot graph space, the target is the shifted weighted `W02`, and the operator is the
continuous extension of the choice-free intrinsic Hessian trace.

The key statement is not coordinate-specific: on every canonical raw representative the
completed map is exactly the `L²` class of `p ↦ tr_g (Hess u)(p)`.  The displayed diagonal
formula fixes the geometer sign convention as `+∑ᵢ Hess u(eᵢ,eᵢ)`.

No carrier equivalence, operator equality, coordinate-kernel statement, or endpoint equation is
an input.  This file deliberately constructs only the exact projection-compatible Laplacian
fragment; it does not assemble the other fields of `Paper1AnalyticInput`.
-/

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace SteklovLean.Paper1InvariantLaplacianCarrier

open SteklovLean.GenuineWeakW22
open SteklovLean.InvariantWeakLaplacian
open SteklovLean.InvariantWeakW22
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.Paper1Input
open SteklovLean.SecondOrderPre

/-- The exact dependent type of field (1) of `Paper1AnalyticInput`, isolated from all unrelated
analytic and boundary inputs. -/
structure Paper1LaplacianFields
    (W2 W0 : Type*) [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] where
  lap : W2 →L[ℝ] W0

section FullInputProjection

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]

/-- Forgetting all unrelated fields of a full Paper 1 package gives the Laplacian fragment
literally, without a transport or equality premise. -/
def paper1AnalyticInputLaplacianFields
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    Paper1LaplacianFields W2 W0 where
  lap := P.lap

@[simp] theorem paper1AnalyticInputLaplacianFields_lap
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    (paper1AnalyticInputLaplacianFields P).lap = P.lap := rfl

end FullInputProjection

section InvariantWeakCarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Field (1) of Paper 1 on the concrete invariant weak carrier. -/
noncomputable def invariantWeakPaper1LaplacianFields
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    Paper1LaplacianFields
      (InvariantWeakW22Completion I mu b rho delta hE A)
      (W02 I mu b rho (delta + 2)) where
  lap := invariantWeakLaplacianToW02 I mu b rho delta hE A

@[simp] theorem invariantWeakPaper1LaplacianFields_lap
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    (invariantWeakPaper1LaplacianFields I mu b rho delta hE A).lap =
      invariantWeakLaplacianToW02 I mu b rho delta hE A := rfl

/-- On every canonical raw representative, the Paper 1 field is exactly the raw intrinsic
trace-Hessian map.  This statement is independent of ambient coordinates and minimality. -/
theorem invariantWeakPaper1LaplacianFields_coe
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I mu b rho delta hE A) :
    (invariantWeakPaper1LaplacianFields I mu b rho delta hE A).lap
        (u : InvariantWeakW22Completion I mu b rho delta hE A) =
      invariantWeakTraceToW02 I mu b rho delta hE A u :=
  invariantWeakLaplacianToW02_coe I mu b rho delta hE A u

/-- Expanded representative formula: the value above is literally the weighted `L²` class of
the pointwise intrinsic Hessian trace. -/
theorem invariantWeakPaper1LaplacianFields_coe_eq_toLp_intrinsicTrace
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I mu b rho delta hE A) :
    let ht := invariantWeakTrace_memLp_two I mu b rho delta hE A u
    let ht' : MemLp
        (weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I mu b u)) 2
        (MS.mu0 I mu b rho (delta + 2)) := by
      rw [← MS.mu2_eq_mu0_shift_two I mu b rho delta]
      exact ht
    (invariantWeakPaper1LaplacianFields I mu b rho delta hE A).lap
        (u : InvariantWeakW22Completion I mu b rho delta hE A) =
      ht'.toLp
        (weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I mu b u)) := by
  rw [invariantWeakPaper1LaplacianFields_coe]
  rfl

/-- Geometer sign convention: the scalar trace used by the Paper 1 field is the positive sum
of the Hessian diagonal in every orthonormal tangent basis. -/
theorem invariantWeakPaper1Laplacian_geometer_sign
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I mu b rho delta hE A) (p : M)
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I mu b u) p =
      ∑ i, (InvariantWeakW22T.raw I mu b u).hessian p (e i) (e i) :=
  weakIntrinsicHessianTrace_eq_sum_diagonal I A
    (InvariantWeakW22T.raw I mu b u) p e

end InvariantWeakCarrier

end SteklovLean.Paper1InvariantLaplacianCarrier

section AxiomCheck

/-- info: 'SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1LaplacianFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1LaplacianFields

/-- info: 'SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1LaplacianFields_coe_eq_toLp_intrinsicTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1LaplacianFields_coe_eq_toLp_intrinsicTrace

/-- info: 'SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1Laplacian_geometer_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1InvariantLaplacianCarrier.invariantWeakPaper1Laplacian_geometer_sign

end AxiomCheck
