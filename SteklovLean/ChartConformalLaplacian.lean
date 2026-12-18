module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.ChartDirectionalDerivatives
public import SteklovLean.ConformalConnectionTrace
public import SteklovLean.LocalMetricGradient
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

/-! # The actual covariant Laplacian in a conformal manifold chart

The coordinate fields, their commuting brackets and their scalar second derivatives are
constructed from the supplied genuine C² chart. The metric is the actual Riemannian bundle.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Manifold Module Filter InnerProductSpace
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace Laplacian

namespace SteklovLean.ChartConformalLaplacian

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

theorem field_inner (e : OpenPartialHomeomorph M G)
    (he : e.MDifferentiable I 𝓘(ℝ, G)) {p : M} (hp : p ∈ e.source)
    {c : ℝ} (hc : c ≠ 0)
    (hm : ∀ v w : TangentSpace I p,
      inner ℝ (mvfderiv I e p v) (mvfderiv I e p w) = c * inner ℝ v w)
    (v w : G) :
    inner ℝ (ChartConstantFields.field I e v p) (ChartConstantFields.field I e w p) =
      c⁻¹ * inner ℝ v w := by
  have h := hm (ChartConstantFields.field I e v p) (ChartConstantFields.field I e w p)
  have hv : mvfderiv I e p (ChartConstantFields.field I e v p) = v :=
    ChartConstantFields.derivative_field I e he hp v
  have hw : mvfderiv I e p (ChartConstantFields.field I e w p) = w :=
    ChartConstantFields.derivative_field I e he hp w
  rw [hv, hw] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem scaled_laplacian
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, G) I 2 e.symm e.target)
    (c : M → ℝ) (hc : ∀ q ∈ e.source, c q ≠ 0)
    (hm : ∀ q ∈ e.source, ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I e q v) (mvfderiv I e q w) = c q * inner ℝ v w)
    (b : OrthonormalBasis (Fin 2) ℝ G) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f e.source)
    {p : M} (hp : p ∈ e.source) :
    (c p)⁻¹ * CovariantHessian.laplacian I cov f p = (Δ (f ∘ e.symm)) (e p) := by
  have hg := (LocalMetricGradient.grad_contMDiffAt I e.open_source hf hp).mdifferentiableAt
    one_ne_zero
  have hd : e.MDifferentiable I 𝓘(ℝ, G) :=
    ⟨he.mdifferentiableOn (by norm_num), hi.mdifferentiableOn (by norm_num)⟩
  let X := ChartConstantFields.field I e (b 0)
  let Y := ChartConstantFields.field I e (b 1)
  let L : TangentSpace I p ≃L[ℝ] G :=
    (hd.mfderiv hp).trans (NormedSpace.fromTangentSpace (e p))
  let B : Basis (Fin 2) ℝ (TangentSpace I p) := b.toBasis.map L.symm.toLinearEquiv
  have hb (i : Fin 2) : B i = ChartConstantFields.field I e (b i) p := by
    rw [ChartConstantFields.field_eq_inverse I e hd hp]
    rfl
  have hinner (q : M) (hq : q ∈ e.source) (i j : Fin 2) :
      inner ℝ (ChartConstantFields.field I e (b i) q)
        (ChartConstantFields.field I e (b j) q) = if i = j then (c q)⁻¹ else 0 := by
    rw [field_inner I e hd hq (hc q hq) (hm q hq), b.inner_eq_ite]
    split_ifs <;> simp
  have hequal : (fun q ↦ inner ℝ (X q) (X q)) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ (Y q) (Y q)) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp only [X, Y, hinner q hq, ite_true]
  have horth : (fun q ↦ inner ℝ (X q) (Y q)) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp only [X, Y, hinner q hq, Fin.zero_ne_one, ite_false]
  have hgram : ∀ i j, inner ℝ (B i) (B j) = if i = j then (c p)⁻¹ else 0 := by
    intro i j
    rw [hb, hb]
    exact hinner p hp i j
  have htrace := ConformalConnectionTrace.scaled_laplacian I cov hcov ht X Y p
    (ChartConstantFields.field_mdifferentiable I e he hi hp (b 0))
    (ChartConstantFields.field_mdifferentiable I e he hi hp (b 1))
    (ChartConstantFields.bracket_zero I e he hp (b 0) (b 1))
    hequal horth B (hb 0) (hb 1) (c p)⁻¹ hgram f hg
  have hu : ContDiffOn ℝ 2 (f ∘ e.symm) e.target :=
    (hf.comp hi (fun q hq ↦ e.map_target hq)).contDiffOn
  have hreading : Set.EqOn f ((f ∘ e.symm) ∘ e) e.source := by
    intro q hq
    simp [Function.comp_def, e.left_inv hq]
  rw [htrace, ChartDirectionalDerivatives.second_reading I e hd hp hu hreading,
    ChartDirectionalDerivatives.second_reading I e hd hp hu hreading]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e.symm) b]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Full pointwise equivalence for every C² scalar function on the actual chart source.
All frame and gradient regularity hypotheses have been discharged. -/
theorem laplacian_zero_iff
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, G) I 2 e.symm e.target)
    (c : M → ℝ) (hc : ∀ q ∈ e.source, c q ≠ 0)
    (hm : ∀ q ∈ e.source, ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I e q v) (mvfderiv I e q w) = c q * inner ℝ v w)
    (b : OrthonormalBasis (Fin 2) ℝ G) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f e.source) {p : M} (hp : p ∈ e.source) :
    CovariantHessian.laplacian I cov f p = 0 ↔ (Δ (f ∘ e.symm)) (e p) = 0 := by
  rw [← scaled_laplacian I cov hcov ht e he hi c hc hm b f hf hp, mul_eq_zero]
  simp [inv_ne_zero (hc p hp)]

end SteklovLean.ChartConformalLaplacian

/-- info: 'SteklovLean.ChartConformalLaplacian.field_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConformalLaplacian.field_inner

/-- info: 'SteklovLean.ChartConformalLaplacian.scaled_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConformalLaplacian.scaled_laplacian

/-- info: 'SteklovLean.ChartConformalLaplacian.laplacian_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConformalLaplacian.laplacian_zero_iff
