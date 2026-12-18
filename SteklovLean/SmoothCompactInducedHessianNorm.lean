module

public import SteklovLean.SmoothCompactInducedHessianFields

@[expose] public section

/-! # Exact graph norm of smooth compact induced-Hessian representatives -/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.SmoothCompactInducedHessianNorm
open GenuineWeakW22 InvariantWeakW22
open SmoothCompactCompatibleWeakW22 SmoothCompactInducedHessianFields
open SecondOrderPre ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The canonical smooth compact representative has exactly the physical scalar, differential,
and induced-Hessian weighted graph norm. -/
theorem norm_ofSmoothCompact (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (hfsupp : HasCompactSupport f) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ‖SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
        F A f hf hfsupp‖ =
      weakLpTerm f (MS.mu0 I mu b rho delta) +
      weakLpTerm (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I) (mvfderiv I f))
        (MS.mu1 I mu b rho delta) +
      weakLpTerm (hessianHilbertSchmidtNorm I hE
        (ImmersionLeviCivita.inducedLeviConnection F) f) (MS.mu2 I mu b rho delta) := by
  intro g instMetric instContinuous
  change ‖(SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
    F A f hf hfsupp).1‖ = _
  rw [norm_invariantWeakW22T]
  unfold invariantWeakW22GraphNorm
  change weakLpTerm f (MS.mu0 I mu b rho delta) +
      weakLpTerm (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I) (mvfderiv I f))
        (MS.mu1 I mu b rho delta) +
      weakLpTerm (invariantHessianNorm I hE
        (SmoothCompactCompatibleWeakW22.raw I b F A f
          (SmoothCompactInducedHessianFields.inducedHessianField I F f)))
        (MS.mu2 I mu b rho delta) = _
  rw [SmoothCompactInducedHessianFields.invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm
    I b hE F A f]

/-- The distance between two canonical smooth representatives is exactly the three-slot physical
distance of their scalar, differential, and lowered induced-Hessian fields.  This is the direct
Cauchy criterion consumed by the finite Poisson approximation. -/
theorem dist_ofSmoothCompact (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (hg : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 g)
    (hfsupp : HasCompactSupport f) (hgsupp : HasCompactSupport g) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    dist
      (SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
        F A f hf hfsupp)
      (SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
        F A g hg hgsupp) =
      weakLpTerm (f - g) (MS.mu0 I mu b rho delta) +
      weakLpTerm
        (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I)
          (fun p ↦ mvfderiv I f p - mvfderiv I g p))
        (MS.mu1 I mu b rho delta) +
      weakLpTerm
        (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (fun p ↦ inducedHessianField I F f p - inducedHessianField I F g p))
        (MS.mu2 I mu b rho delta) := by
  intro metric instMetric instContinuous
  rw [dist_eq_norm]
  change ‖(SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
      F A f hf hfsupp).1 -
    (SmoothCompactInducedHessianFields.ofSmoothCompact I b mu rho delta hE hrho hrhop
      F A g hg hgsupp).1‖ = _
  rw [norm_invariantWeakW22T]
  unfold invariantWeakW22GraphNorm invariantGradientNorm invariantHessianNorm
  rfl

/-- Quantitative convergence of the three physical difference slots makes the canonical smooth
representatives Cauchy in the complete compatible carrier.  No compactness or subsequence is used. -/
theorem cauchySeq_of_physical_slots (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : ℕ → M → ℝ)
    (hf : ∀ n, ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 (f n))
    (hfsupp : ∀ n, HasCompactSupport (f n)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      weakLpTerm (f m - f n) (MS.mu0 I mu b rho delta) +
        weakLpTerm
          (WeakCotangentRiemannian.intrinsicCotangentNorm (I := I)
            (fun p ↦ mvfderiv I (f m) p - mvfderiv I (f n) p))
          (MS.mu1 I mu b rho delta) +
        weakLpTerm
          (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE
            (fun p ↦ inducedHessianField I F (f m) p - inducedHessianField I F (f n) p))
          (MS.mu2 I mu b rho delta) < ε) →
    CauchySeq (fun n ↦ SmoothCompactInducedHessianFields.ofSmoothCompact
      I b mu rho delta hE hrho hrhop F A (f n) (hf n) (hfsupp n)) := by
  intro metric instMetric instContinuous hslots
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hslots ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_ofSmoothCompact I mu b rho delta hE hrho hrhop F A
    (f m) (f n) (hf m) (hf n) (hfsupp m) (hfsupp n)]
  exact hN m hm n hn

end SteklovLean.SmoothCompactInducedHessianNorm

/-- info: 'SteklovLean.SmoothCompactInducedHessianNorm.norm_ofSmoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianNorm.norm_ofSmoothCompact

/-- info: 'SteklovLean.SmoothCompactInducedHessianNorm.dist_ofSmoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianNorm.dist_ofSmoothCompact

/-- info: 'SteklovLean.SmoothCompactInducedHessianNorm.cauchySeq_of_physical_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianNorm.cauchySeq_of_physical_slots
