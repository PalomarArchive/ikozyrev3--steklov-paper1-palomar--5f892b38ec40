module

public import SteklovLean.SmoothCompactInducedHessianNorm

@[expose] public section

/-!
# Restricting the norm of a smooth compact induced-Hessian carrier to its support

All three physical slots of a canonical smooth carrier vanish away from the topological support
of its scalar. Hence any set containing that support retains its entire compatible graph norm.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.SmoothCompactInducedHessianSupportNorm

open GenuineWeakW22 InvariantWeakW22 ImmersionCoordinates
open SmoothCompactInducedHessianFields SmoothCompactInducedHessianNorm
open SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Restricting all physical slots to a set containing the scalar support preserves the full norm
of the canonical smooth compatible carrier. -/
theorem norm_ofSmoothCompact_eq_restrict (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hfsupp : HasCompactSupport f) (D : Set M) (hsupport : tsupport f ⊆ D) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ‖ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfsupp‖ =
      weakLpTerm f ((MS.mu0 I μ b rho delta).restrict D) +
      weakLpTerm
        (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I) (mvfderiv I f))
        ((MS.mu1 I μ b rho delta).restrict D) +
      weakLpTerm (hessianHilbertSchmidtNorm I hE
        (ImmersionLeviCivita.inducedLeviConnection F) f)
        ((MS.mu2 I μ b rho delta).restrict D) := by
  intro metric instMetric instContinuous
  set_option linter.style.haveILetI false in
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  have h0 : support f ⊆ D := fun p hp ↦ hsupport (subset_tsupport f hp)
  have h1 : support
      (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I) (mvfderiv I f)) ⊆ D := by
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
      (ImmersionLeviCivita.inducedLeviConnection F) f) ⊆ D := by
    intro p hp
    apply hsupport
    by_contra hnot
    apply hp
    exact CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport
      I (ImmersionLeviCivita.inducedLeviConnection F)
      (fun x j ↦ pointwiseOrthonormalBasisFin2 I hE x j)
      ((ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero) hnot
  rw [norm_ofSmoothCompact I μ b rho delta hE hrho hpos F A f hf hfsupp]
  unfold weakLpTerm
  let u := (ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfsupp).1
  have hu := InvariantWeakW22T.data I μ b u
  have hm2 := hu.hessian_mem.aestronglyMeasurable
  change AEStronglyMeasurable (invariantHessianNorm I hE
    (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f))) _ at hm2
  rw [invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm I b hE F A f] at hm2
  rw [eLpNorm_restrict_eq_of_support_subset (f := f) hu.value_mem.aestronglyMeasurable h0,
    eLpNorm_restrict_eq_of_support_subset
      (f := WeakCotangentRiemannian.intrinsicCotangentNorm I (mvfderiv I f)) hu.gradient_mem.aestronglyMeasurable h1,
    eLpNorm_restrict_eq_of_support_subset hm2 h2]

/-- If one set contains both scalar supports, restricting the three physical difference slots to
that set preserves the distance between the two canonical smooth carriers. -/
theorem dist_ofSmoothCompact_eq_restrict (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfsupp : HasCompactSupport f) (hgsupp : HasCompactSupport g)
    (D : Set M) (hsupport : tsupport f ∪ tsupport g ⊆ D) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    dist (ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfsupp)
        (ofSmoothCompact I b μ rho delta hE hrho hpos F A g hg hgsupp) =
      weakLpTerm (f - g) ((MS.mu0 I μ b rho delta).restrict D) +
      weakLpTerm
        (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I)
          (fun p ↦ mvfderiv I f p - mvfderiv I g p))
        ((MS.mu1 I μ b rho delta).restrict D) +
      weakLpTerm
        (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (fun p ↦ inducedHessianField I F f p - inducedHessianField I F g p))
        ((MS.mu2 I μ b rho delta).restrict D) := by
  intro metric instMetric instContinuous
  set_option linter.style.haveILetI false in
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  have h0 : support (f - g) ⊆ D := by
    intro p hp
    by_contra hpD
    have hpf : p ∉ tsupport f := fun h ↦ hpD (hsupport (Or.inl h))
    have hpg : p ∉ tsupport g := fun h ↦ hpD (hsupport (Or.inr h))
    exact hp (by simp [image_eq_zero_of_notMem_tsupport hpf,
      image_eq_zero_of_notMem_tsupport hpg])
  have h1 : support
      (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I)
        (fun p ↦ mvfderiv I f p - mvfderiv I g p)) ⊆ D := by
    intro p hp
    by_contra hpD
    have hpf : p ∉ tsupport f := fun h ↦ hpD (hsupport (Or.inl h))
    have hpg : p ∉ tsupport g := fun h ↦ hpD (hsupport (Or.inr h))
    have hzf : mvfderiv I f p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContGrad.mvfderiv_eq_inner_grad,
        ContGrad.grad_eq_zero_of_notMem_tsupport I hpf]
      simp
    have hzg : mvfderiv I g p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContGrad.mvfderiv_eq_inner_grad,
        ContGrad.grad_eq_zero_of_notMem_tsupport I hpg]
      simp
    apply hp
    change ‖mvfderiv I f p - mvfderiv I g p‖ = 0
    rw [hzf, hzg, sub_self]
    exact ContinuousLinearMap.opNorm_zero
  have h2 : support
      (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (fun p ↦ inducedHessianField I F f p - inducedHessianField I F g p)) ⊆ D := by
    intro p hp
    by_contra hpD
    have hpf : p ∉ tsupport f := fun h ↦ hpD (hsupport (Or.inl h))
    have hpg : p ∉ tsupport g := fun h ↦ hpD (hsupport (Or.inr h))
    have hzf := CovariantHessian.hessian_eq_zero_of_notMem_tsupport
      I (ImmersionLeviCivita.inducedLeviConnection F)
      ((ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero) hpf
    have hzg := CovariantHessian.hessian_eq_zero_of_notMem_tsupport
      I (ImmersionLeviCivita.inducedLeviConnection F)
      ((ContGrad.contMDiff_grad_of_contMDiff_two I hg).mdifferentiableAt one_ne_zero) hpg
    apply hp
    unfold WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
    simp [inducedHessianField, hzf, hzg]
  rw [dist_ofSmoothCompact I μ b rho delta hE hrho hpos F A
    f g hf hg hfsupp hgsupp]
  unfold weakLpTerm
  let u := (ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfsupp).1
  let v := (ofSmoothCompact I b μ rho delta hE hrho hpos F A g hg hgsupp).1
  have huv := InvariantWeakW22T.data I μ b (u - v)
  rw [eLpNorm_restrict_eq_of_support_subset (f := f - g) huv.value_mem.aestronglyMeasurable h0,
    eLpNorm_restrict_eq_of_support_subset
      (f := WeakCotangentRiemannian.intrinsicCotangentNorm I
        (fun p ↦ mvfderiv I f p - mvfderiv I g p)) huv.gradient_mem.aestronglyMeasurable h1,
    eLpNorm_restrict_eq_of_support_subset
      (f := WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (fun p ↦ inducedHessianField I F f p - inducedHessianField I F g p)) huv.hessian_mem.aestronglyMeasurable h2]

end SteklovLean.SmoothCompactInducedHessianSupportNorm

section AxiomCheck

/-- info: 'SteklovLean.SmoothCompactInducedHessianSupportNorm.norm_ofSmoothCompact_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSupportNorm.norm_ofSmoothCompact_eq_restrict

/-- info: 'SteklovLean.SmoothCompactInducedHessianSupportNorm.dist_ofSmoothCompact_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSupportNorm.dist_ofSmoothCompact_eq_restrict

end AxiomCheck
