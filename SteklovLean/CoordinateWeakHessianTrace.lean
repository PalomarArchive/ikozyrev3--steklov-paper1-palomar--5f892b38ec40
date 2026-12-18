module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CoordinateSemanticInvariantWeakW22
public import SteklovLean.IntrinsicHessianTrace
public import SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-!
# Trace of the semantic weak coordinate Hessian

This module identifies the invariant fibrewise trace of the genuine coordinate Hessian with the
already constructed induced Levi--Civita coordinate Laplacian.  Geometric minimality therefore
makes all three traces vanish pointwise.  The semantic corrected-Hessian package then transports
that pointwise statement to its glued weak Hessian almost everywhere.

There is no completion or unbounded-operator construction here: the result is the exact scalar
trace identity needed by a later weak-Laplacian kernel consumer.
-/

open Bundle Manifold Set MeasureTheory
open scoped BigOperators Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SteklovLean.CoordinateWeakHessianTrace

open SteklovLean
open SteklovLean.CoordinateWeakD1
open SteklovLean.CoordinateWeakD2
open SteklovLean.CoordinateSemanticInvariantWeakW22
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.RegularEndCoordinateGlobalAssembly

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]

/-- Intrinsic trace computed with the genuine pullback metric of the immersion.  The metric is
fixed explicitly so the declaration cannot accidentally use an unrelated ambient instance. -/
def pullbackIntrinsicHessianTrace
    (F : C2Immersion (M := M) I)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  intrinsicTrace (Q p)

/-- The coordinate trace is exactly the existing induced Levi--Civita trace-Hessian. -/
theorem pullbackIntrinsicHessianTrace_coordinate_eq_laplacian
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin 3) (p : M) :
    pullbackIntrinsicHessianTrace I F (coordinateIntrinsicHessian F i) p =
      let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
        ⟨g.toRiemannianMetric⟩
      CovariantHessian.laplacian I (inducedLeviConnection F)
        (F.immersionCoordinate i) p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  let e := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  dsimp only [pullbackIntrinsicHessianTrace]
  rw [intrinsicTrace_eq_sum_diagonal (coordinateIntrinsicHessian F i p) e]
  rw [coordinateLaplacian_eq_scalarTrace F hE i p]
  unfold scalarTrace
  apply Finset.sum_congr rfl
  intro a ha
  rw [coordinateIntrinsicHessian_eq_gauss]
  rw [coordinateScalarForm_apply, ambientPointwiseSecondFundamentalForm_apply]
  exact (ambientCoordinate_eq_inner_standardVector i
    (ImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm
      F p (e a) (e a) : Ambient3)).symm

/-- Minimality makes the invariant trace of every genuine coordinate Hessian vanish pointwise. -/
theorem pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) (i : Fin 3) (p : M) :
    pullbackIntrinsicHessianTrace I F (coordinateIntrinsicHessian F i) p = 0 := by
  rw [pullbackIntrinsicHessianTrace_coordinate_eq_laplacian I F hE i p]
  exact all_coordinateLaplacians_eq_zero_of_minimal F hE hminimal i p

/-- The glued semantic weak Hessian has zero pullback-metric intrinsic trace almost everywhere
when the underlying immersion is minimal. -/
theorem semanticHessianTrace_ae_eq_zero_of_minimal
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {F : C2Immersion (M := M) I} {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V)
    (hminimal : IsMinimalImmersion F hE) :
    ∀ᵐ p ∂MS.mu2 I mu b rho delta,
      pullbackIntrinsicHessianTrace I F S.d2.glued.field p = 0 := by
  filter_upwards [S.hessian_ae_eq_coordinateIntrinsicHessian I mu b] with p hp
  unfold pullbackIntrinsicHessianTrace
  dsimp only
  rw [hp]
  exact pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal I F hE hminimal i p

/-- Simultaneous almost-everywhere zero-trace statement for all three semantic coordinate
packages. -/
theorem all_hessianTraces_ae_eq_zero_of_minimal
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {F : C2Immersion (M := M) I} {centres : ℕ → M} {V : ℕ → Set E}
    (S : ∀ i : Fin 3,
      CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V)
    (hminimal : IsMinimalImmersion F hE) :
    ∀ i : Fin 3, ∀ᵐ p ∂MS.mu2 I mu b rho delta,
      pullbackIntrinsicHessianTrace I F (S i).d2.glued.field p = 0 :=
  fun i ↦ semanticHessianTrace_ae_eq_zero_of_minimal I mu b (S i) hminimal

end SteklovLean.CoordinateWeakHessianTrace

section AxiomCheck

/-- info: 'SteklovLean.CoordinateWeakHessianTrace.pullbackIntrinsicHessianTrace_coordinate_eq_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakHessianTrace.pullbackIntrinsicHessianTrace_coordinate_eq_laplacian

/-- info: 'SteklovLean.CoordinateWeakHessianTrace.pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakHessianTrace.pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal

/-- info: 'SteklovLean.CoordinateWeakHessianTrace.semanticHessianTrace_ae_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakHessianTrace.semanticHessianTrace_ae_eq_zero_of_minimal

/-- info: 'SteklovLean.CoordinateWeakHessianTrace.all_hessianTraces_ae_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakHessianTrace.all_hessianTraces_ae_eq_zero_of_minimal

end AxiomCheck
