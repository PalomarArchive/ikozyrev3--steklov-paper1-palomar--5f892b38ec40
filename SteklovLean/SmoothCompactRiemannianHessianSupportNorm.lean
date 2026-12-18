module

public import SteklovLean.RiemannianPoissonW22Carrier
public import SteklovLean.RiemannianRawSecondCoordinateTransfer

@[expose] public section

/-!
# Support restriction for smooth intrinsic Hessian carriers

All three physical slots of the canonical smooth intrinsic carrier vanish
away from the topological support of its scalar.  Hence a set containing
that support retains the whole graph norm.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.SmoothCompactRiemannianHessianSupportNorm

open GenuineWeakW22 InvariantWeakW22 SecondOrderPre
open SmoothCompactRiemannianHessianFields

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Restricting to any set containing the scalar support preserves the full
norm of the canonical smooth intrinsic compatible carrier. -/
theorem norm_ofSmoothCompact_eq_restrict
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hfsupp : HasCompactSupport f) (D : Set M) (hsupport : tsupport f ⊆ D) :
    ‖ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfsupp‖ =
      weakLpTerm f ((MS.mu0 I mu b rho delta).restrict D) +
      weakLpTerm (Pointwise.dfNorm I f)
        ((MS.mu1 I mu b rho delta).restrict D) +
      weakLpTerm (hessianHilbertSchmidtNorm I hE
        (RiemannianLeviCivita.connection (M := M) I) f)
        ((MS.mu2 I mu b rho delta).restrict D) := by
  have h0 : support f ⊆ D := fun p hp ↦ hsupport (subset_tsupport f hp)
  have h1 : support (Pointwise.dfNorm I f) ⊆ D := by
    intro p hp
    apply hsupport
    by_contra hnot
    apply hp
    have hz : mvfderiv I f p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContGrad.mvfderiv_eq_inner_grad,
        ContGrad.grad_eq_zero_of_notMem_tsupport I hnot]
      simp
    change ‖mvfderiv I f p‖ = 0
    rw [hz]
    exact ContinuousLinearMap.opNorm_zero
  have h2 : support (hessianHilbertSchmidtNorm I hE
      (RiemannianLeviCivita.connection (M := M) I) f) ⊆ D := by
    intro p hp
    apply hsupport
    by_contra hnot
    apply hp
    exact CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport
      I (RiemannianLeviCivita.connection (M := M) I)
      (fun x j ↦ pointwiseOrthonormalBasisFin2 I hE x j)
      ((ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero) hnot
  rw [show ‖ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfsupp‖ =
      weakLpTerm f (MS.mu0 I mu b rho delta) +
      weakLpTerm (Pointwise.dfNorm I f) (MS.mu1 I mu b rho delta) +
      weakLpTerm (hessianHilbertSchmidtNorm I hE
        (RiemannianLeviCivita.connection (M := M) I) f)
        (MS.mu2 I mu b rho delta) by
    change ‖(ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfsupp).1‖ = _
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    change weakLpTerm f (MS.mu0 I mu b rho delta) +
        weakLpTerm (fun p ↦ ‖mvfderiv I f p‖) (MS.mu1 I mu b rho delta) +
        weakLpTerm (invariantHessianNorm I hE
          (SmoothCompactConnectionCompatibleWeakW22.raw I b
            (RiemannianChartHessian.coefficients I) A f
            (intrinsicHessianField I f))) (MS.mu2 I mu b rho delta) = _
    rw [show (fun p ↦ ‖mvfderiv I f p‖) = Pointwise.dfNorm I f by rfl,
      invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm I b hE A f]]
  unfold weakLpTerm
  let u := (ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfsupp).1
  have hu := InvariantWeakW22T.data I mu b u
  have hm2 := hu.hessian_mem.aestronglyMeasurable
  change AEStronglyMeasurable (invariantHessianNorm I hE
    (SmoothCompactConnectionCompatibleWeakW22.raw I b
      (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f))) _ at hm2
  rw [invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm I b hE A f] at hm2
  rw [eLpNorm_restrict_eq_of_support_subset (f := f) hu.value_mem.aestronglyMeasurable h0,
    eLpNorm_restrict_eq_of_support_subset (f := Pointwise.dfNorm I f)
      hu.gradient_mem.aestronglyMeasurable h1,
    eLpNorm_restrict_eq_of_support_subset hm2 h2]

#print axioms norm_ofSmoothCompact_eq_restrict

end SteklovLean.SmoothCompactRiemannianHessianSupportNorm
