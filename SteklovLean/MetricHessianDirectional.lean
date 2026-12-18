module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.CovariantHessian
public import SteklovLean.TangentContorsion

@[expose] public section

/-! # Directional formula for the actual metric Hessian

Metric compatibility identifies the Hessian with the differentiated first directional
derivative minus the connection correction. The scalar function is arbitrary; no harmonicity
or membership in a weak harmonic kernel is assumed.
-/

noncomputable section
open Bundle Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.MetricHessianDirectional

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

theorem inner_hessian_eq (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov)
    (f : M → ℝ) (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hg : MDifferentiableAt I I.tangent (T% (ContGrad.grad I f)) p) :
    inner ℝ (CovariantHessian.hessian I cov f p (X p)) (Y p) =
      mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (X p) -
        mvfderiv I f p (cov Y p (X p)) := by
  unfold TangentContorsion.TangentMetricCompatible at hcov
  rw [CovariantDerivative.isMetricCompatible_iff] at hcov
  have h := hcov hX hg hY
  have he : (fun q ↦ inner ℝ (ContGrad.grad I f q) (Y q)) =
      (fun q ↦ mvfderiv I f q (Y q)) := by
    funext q
    exact (ContGrad.mvfderiv_eq_inner_grad I f q (Y q)).symm
  rw [he] at h
  change _ = inner ℝ (CovariantHessian.hessian I cov f p (X p)) (Y p) +
    inner ℝ (ContGrad.grad I f p) (cov Y p (X p)) at h
  rw [← ContGrad.mvfderiv_eq_inner_grad] at h
  linarith

end SteklovLean.MetricHessianDirectional

/-- info: 'SteklovLean.MetricHessianDirectional.inner_hessian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MetricHessianDirectional.inner_hessian_eq
