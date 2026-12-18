module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.MetricHessianDirectional
public import SteklovLean.ConformalFrameTrace

@[expose] public section

/-! # Cancellation of the connection trace in a conformal coordinate frame

The cancellation is derived from local equal lengths, local orthogonality, metric
compatibility and zero torsion for commuting vector fields. No scalar harmonicity is assumed.
The separate geometric task is to construct these fields from the actual conformal chart.
-/

noncomputable section
open Bundle Manifold Module VectorField
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.ConformalConnectionTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

theorem connection_sum_zero
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hc : mlieBracket I X Y p = 0)
    (he : (fun q ↦ inner ℝ (X q) (X q)) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ (Y q) (Y q)))
    (ho : (fun q ↦ inner ℝ (X q) (Y q)) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)))
    (b : Basis (Fin 2) ℝ (TangentSpace I p)) (hb0 : b 0 = X p) (hb1 : b 1 = Y p) :
    cov X p (X p) + cov Y p (Y p) = 0 := by
  have hcomm := (cov.torsion_eq_zero_iff.mp ht) hX hY
  rw [hc, sub_eq_zero] at hcomm
  unfold TangentContorsion.TangentMetricCompatible at hcov
  rw [CovariantDerivative.isMetricCompatible_iff] at hcov
  have hxx := hcov hX hX hX
  have hxyy := hcov hX hY hY
  have hyxx := hcov hY hX hX
  have hyy := hcov hY hY hY
  have hxxy := hcov hX hX hY
  have hyxy := hcov hY hX hY
  have he' : mvfderiv I (fun q ↦ inner ℝ (X q) (X q)) p =
      mvfderiv I (fun q ↦ inner ℝ (Y q) (Y q)) p := by
    ext v
    exact congrArg (fun L ↦ (L v : ℝ)) (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
  have ho' : mvfderiv I (fun q ↦ inner ℝ (X q) (Y q)) p = 0 := by
    have h : mvfderiv I (fun q ↦ inner ℝ (X q) (Y q)) p =
        mvfderiv I (fun _ : M ↦ (0 : ℝ)) p := by
      ext v
      exact congrArg (fun L ↦ (L v : ℝ)) (ho.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
    simpa only [mvfderiv_const] using h
  dsimp only at hxx hxyy hyxx hyy hxxy hyxy
  rw [he'] at hxx hyxx
  rw [ho', zero_apply] at hxxy hyxy
  rw [hcomm] at hxyy hxxy
  have hx : inner ℝ (cov X p (X p) + cov Y p (Y p)) (X p) = 0 := by
    rw [inner_add_left]
    simp only [real_inner_comm] at hxx hxyy hyxy ⊢
    linarith
  have hy : inner ℝ (cov X p (X p) + cov Y p (Y p)) (Y p) = 0 := by
    rw [inner_add_left]
    simp only [real_inner_comm] at hyxx hyy hxxy ⊢
    linarith
  apply ext_inner_right ℝ
  intro v
  conv_lhs => rw [← b.sum_repr v]
  simp only [inner_sum, real_inner_smul_right, inner_zero_left]
  rw [Fin.sum_univ_two, hb0, hb1, hx, hy]
  simp

/-- The actual trace of the covariant derivative of the metric gradient, in commuting
conformal directions. The factor is the squared length of either coordinate vector. -/
theorem scaled_laplacian
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hc : mlieBracket I X Y p = 0)
    (he : (fun q ↦ inner ℝ (X q) (X q)) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ (Y q) (Y q)))
    (ho : (fun q ↦ inner ℝ (X q) (Y q)) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)))
    (b : Basis (Fin 2) ℝ (TangentSpace I p)) (hb0 : b 0 = X p) (hb1 : b 1 = Y p)
    (a : ℝ) (hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then a else 0)
    (f : M → ℝ)
    (hg : MDifferentiableAt I I.tangent (T% (ContGrad.grad I f)) p) :
    a * CovariantHessian.laplacian I cov f p =
      mvfderiv I (fun q ↦ mvfderiv I f q (X q)) p (X p) +
      mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (Y p) := by
  have hcancel := connection_sum_zero I cov hcov ht X Y p hX hY hc he ho b hb0 hb1
  letI : FiniteDimensional ℝ (TangentSpace I p) := Module.Finite.of_basis b
  have htrace := ConformalFrameTrace.scaled_trace b a hb
    (CovariantHessian.hessian I cov f p).toLinearMap
  change a * CovariantHessian.laplacian I cov f p =
    inner ℝ (b 0) (CovariantHessian.hessian I cov f p (b 0)) +
    inner ℝ (b 1) (CovariantHessian.hessian I cov f p (b 1)) at htrace
  rw [htrace, hb0, hb1, real_inner_comm _ (X p), real_inner_comm _ (Y p),
    MetricHessianDirectional.inner_hessian_eq I cov hcov f X X p hX hX hg,
    MetricHessianDirectional.inner_hessian_eq I cov hcov f Y Y p hY hY hg]
  have hzero := congrArg (mvfderiv I f p) hcancel
  rw [map_add, map_zero] at hzero
  linarith

/-- Harmonicity for every scalar function with differentiable metric gradient; this statement
still exposes the coordinate-frame hypotheses which the geometric chart must discharge. -/
theorem laplacian_zero_iff
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hc : mlieBracket I X Y p = 0)
    (he : (fun q ↦ inner ℝ (X q) (X q)) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ (Y q) (Y q)))
    (ho : (fun q ↦ inner ℝ (X q) (Y q)) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)))
    (b : Basis (Fin 2) ℝ (TangentSpace I p)) (hb0 : b 0 = X p) (hb1 : b 1 = Y p)
    {a : ℝ} (ha : a ≠ 0)
    (hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then a else 0)
    (f : M → ℝ)
    (hg : MDifferentiableAt I I.tangent (T% (ContGrad.grad I f)) p) :
    CovariantHessian.laplacian I cov f p = 0 ↔
      mvfderiv I (fun q ↦ mvfderiv I f q (X q)) p (X p) +
      mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (Y p) = 0 := by
  rw [← scaled_laplacian I cov hcov ht X Y p hX hY hc he ho b hb0 hb1 a hb f hg,
    mul_eq_zero]
  simp [ha]

end SteklovLean.ConformalConnectionTrace

/-- info: 'SteklovLean.ConformalConnectionTrace.connection_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalConnectionTrace.connection_sum_zero

/-- info: 'SteklovLean.ConformalConnectionTrace.scaled_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalConnectionTrace.scaled_laplacian

/-- info: 'SteklovLean.ConformalConnectionTrace.laplacian_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalConnectionTrace.laplacian_zero_iff
