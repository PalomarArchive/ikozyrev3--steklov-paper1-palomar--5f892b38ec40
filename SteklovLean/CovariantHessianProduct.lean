module

public import SteklovLean.CovariantHessian

@[expose] public section

/-!
# Product rule for the covariant Hessian

The cutoff-at-infinity argument needs the full four-term second Leibniz
identity.  This file proves it directly from the metric-gradient product rule
and the defining Leibniz rule of a covariant derivative.
-/

open Bundle Manifold
open scoped Manifold Topology

noncomputable section

namespace SteklovLean.CovariantHessianProduct

open ContGrad CovariantHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Pointwise metric-gradient product rule with the canonical gradient, rather
than merely an existential representing field. -/
theorem grad_mul {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (p : M) :
    grad I (fun q ↦ f q * g q) p =
      f p • grad I g p + g p • grad I f p := by
  apply ext_inner_right ℝ
  intro v
  rw [← mvfderiv_eq_inner_grad I (fun q ↦ f q * g q) p v]
  change mvfderiv I (f * g) p v = _
  rw [mvfderiv_mul (hf p) (hg p)]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left, mvfderiv_eq_inner_grad]

/-- Differentiability of the metric gradient is stable under products. -/
theorem HasDiffGrad.mul {f g : M → ℝ} (hf : HasDiffGrad I f) (hg : HasDiffGrad I g) :
    HasDiffGrad I (fun p ↦ f p * g p) := by
  have hfd : MDifferentiable I 𝓘(ℝ, ℝ) f := mdifferentiable_of_hasContGrad I hf.1
  have hgd : MDifferentiable I 𝓘(ℝ, ℝ) g := mdifferentiable_of_hasContGrad I hg.1
  refine ⟨ContGrad.HasContGrad.mul I hf.1 hg.1, ?_⟩
  have hgrad : grad I (fun p ↦ f p * g p) =
      f • grad I g + g • grad I f := by
    funext p
    exact grad_mul I hfd hgd p
  intro p
  rw [hgrad]
  exact mdifferentiableAt_add_section
    ((hfd p).smul_section (hg.2 p))
    ((hgd p).smul_section (hf.2 p))

/-- The full second Leibniz identity.  The last two rank-one operators are
the two ordered gradient cross terms. -/
theorem hessian_mul (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    {f g : M → ℝ} (hf : HasDiffGrad I f) (hg : HasDiffGrad I g) (p : M) :
    hessian I cov (fun q ↦ f q * g q) p =
      f p • hessian I cov g p + g p • hessian I cov f p +
        (mvfderiv I f p).smulRight (grad I g p) +
          (mvfderiv I g p).smulRight (grad I f p) := by
  have hfd : MDifferentiable I 𝓘(ℝ, ℝ) f := mdifferentiable_of_hasContGrad I hf.1
  have hgd : MDifferentiable I 𝓘(ℝ, ℝ) g := mdifferentiable_of_hasContGrad I hg.1
  unfold hessian
  have hgrad : grad I (fun q ↦ f q * g q) =
      f • grad I g + g • grad I f := by
    funext q
    exact grad_mul I hfd hgd q
  rw [hgrad]
  rw [cov.isCovariantDerivativeOn.add
    ((hfd p).smul_section (hg.2 p))
    ((hgd p).smul_section (hf.2 p))]
  rw [cov.isCovariantDerivativeOn.leibniz (hg.2 p) (hfd p)]
  rw [cov.isCovariantDerivativeOn.leibniz (hf.2 p) (hgd p)]
  abel

/-- A factorized chain rule.  Once the gradient of `u` is known to be the
scalar field `a` times the gradient of `f`, its Hessian is `a Hess(f)` plus
the rank-one derivative of `a`.  For `u = ψ ∘ f`, `a = ψ' ∘ f`. -/
theorem hessian_of_grad_eq_smul
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    {f u a : M → ℝ} (hf : HasDiffGrad I f)
    (ha : MDifferentiable I 𝓘(ℝ, ℝ) a)
    (hgrad : grad I u = a • grad I f) (p : M) :
    hessian I cov u p =
      a p • hessian I cov f p +
        (mvfderiv I a p).smulRight (grad I f p) := by
  unfold hessian
  rw [hgrad]
  exact cov.isCovariantDerivativeOn.leibniz (hf.2 p) (ha p)

/-- Operator-norm form of the four-term Leibniz estimate. -/
theorem norm_hessian_mul_le
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    {f g : M → ℝ} (hf : HasDiffGrad I f) (hg : HasDiffGrad I g) (p : M) :
    ‖hessian I cov (fun q ↦ f q * g q) p‖ ≤
      |f p| * ‖hessian I cov g p‖ + |g p| * ‖hessian I cov f p‖ +
        Pointwise.dfNorm I f p * Pointwise.dfNorm I g p +
          Pointwise.dfNorm I g p * Pointwise.dfNorm I f p := by
  rw [hessian_mul I cov hf hg p]
  let A := f p • hessian I cov g p
  let B := g p • hessian I cov f p
  let C := (mvfderiv I f p).smulRight (grad I g p)
  let D := (mvfderiv I g p).smulRight (grad I f p)
  have hA : ‖A‖ ≤ |f p| * ‖hessian I cov g p‖ := by
    simpa only [A, Real.norm_eq_abs] using
      ContinuousLinearMap.opNorm_smul_le (f p) (hessian I cov g p)
  have hB : ‖B‖ ≤ |g p| * ‖hessian I cov f p‖ := by
    simpa only [B, Real.norm_eq_abs] using
      ContinuousLinearMap.opNorm_smul_le (g p) (hessian I cov f p)
  have hC : ‖C‖ = Pointwise.dfNorm I f p * Pointwise.dfNorm I g p := by
    dsimp only [C]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_grad I g p]
    rfl
  have hD : ‖D‖ = Pointwise.dfNorm I g p * Pointwise.dfNorm I f p := by
    dsimp only [D]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_grad I f p]
    rfl
  calc
    ‖A + B + C + D‖ ≤ ‖A + B + C‖ + ‖D‖ := norm_add_le (A + B + C) D
    _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := by
      gcongr
      exact norm_add_le (A + B) C
    _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
      gcongr
      exact norm_add_le A B
    _ ≤ ((|f p| * ‖hessian I cov g p‖ + |g p| * ‖hessian I cov f p‖) +
        ‖C‖) + ‖D‖ := by gcongr
    _ = _ := by rw [hC, hD]

end SteklovLean.CovariantHessianProduct

section AxiomCheck

/-- info: 'SteklovLean.CovariantHessianProduct.grad_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianProduct.grad_mul

/-- info: 'SteklovLean.CovariantHessianProduct.HasDiffGrad.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianProduct.HasDiffGrad.mul

/-- info: 'SteklovLean.CovariantHessianProduct.hessian_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianProduct.hessian_mul

/-- info: 'SteklovLean.CovariantHessianProduct.hessian_of_grad_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianProduct.hessian_of_grad_eq_smul

/-- info: 'SteklovLean.CovariantHessianProduct.norm_hessian_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianProduct.norm_hessian_mul_le

end AxiomCheck
