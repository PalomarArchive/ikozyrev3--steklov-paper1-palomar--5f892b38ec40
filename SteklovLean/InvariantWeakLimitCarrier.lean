module

public import SteklovLean.InvariantFieldChartLimits

@[expose] public section

/-!
# Realizing weak field limits in the compatible invariant carrier

The scalar and tensor limits are assembled using their canonical chart-frame
readings. The connection equation is verified on a basis of each tangent fibre.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantWeakLimitCarrier

open GenuineWeakW22 InvariantWeakW22 InvariantFieldLimits InvariantFieldChartLimits
open InvariantWeakCoefficientBounds LeviCompatibleWeakW22 ImmersionCoordinates
open WeakCotangentGluing WeakCotangentTransition WeakCorrectedHessianGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Covectors are determined by the actual chart frame on its full source. -/
theorem cotangent_eq_of_chartFrame {c p : M} (hp : p ∈ (extChartAt I c).source)
    {G G' : TangentSpace I p →L[ℝ] ℝ}
    (h : ∀ i, G (chartFrameFib I c p (b i)) = G' (chartFrameFib I c p (b i))) : G = G' := by
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  have hp' : p ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
  apply ContinuousLinearMap.coe_injective
  apply (RiemannianGradient.frameBasis τ b hp').ext
  intro i
  change G (RiemannianGradient.frameBasis τ b hp' i) = G' (RiemannianGradient.frameBasis τ b hp' i)
  simpa only [RiemannianGradient.frameBasis_apply, chartFrameFib_basis_eq_frame I b c p hp] using h i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Bilinear fields are determined by their values on pairs of chart-frame vectors. -/
theorem covariant2_eq_of_chartFrame {c p : M} (hp : p ∈ (extChartAt I c).source)
    {Q Q' : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ}
    (h : ∀ i j, Q (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) =
      Q' (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) : Q = Q' := by
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  have hp' : p ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
  apply ContinuousLinearMap.coe_injective
  apply (RiemannianGradient.frameBasis τ b hp').ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (RiemannianGradient.frameBasis τ b hp').ext
  intro j
  change Q (RiemannianGradient.frameBasis τ b hp' i) (RiemannianGradient.frameBasis τ b hp' j) =
    Q' (RiemannianGradient.frameBasis τ b hp' i) (RiemannianGradient.frameBasis τ b hp' j)
  simpa only [RiemannianGradient.frameBasis_apply, chartFrameFib_basis_eq_frame I b c p hp] using h i j

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Reconstructing a covector from its own chart readings returns that covector. -/
theorem localCotangentField_of_frame_readings {c p : M} (hp : p ∈ (extChartAt I c).source)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) :
    G p = localCotangentField I b c (fun i p ↦ G p (chartFrameFib I c p (b i))) p := by
  apply cotangent_eq_of_chartFrame I b hp
  intro i
  rw [localCotangentField_apply_chartFrame I b c p hp]

/-- Reconstructing a bilinear field from its own chart readings returns that field. -/
theorem localCovariant2Field_of_frame_readings {c p : M} (hp : p ∈ (extChartAt I c).source)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    Q p = localCovariant2Field I b c
      (fun i j p ↦ Q p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) p := by
  apply covariant2_eq_of_chartFrame I b hp
  intro i j
  have h := IntrinsicChartNorm.localCovariant2Field_frame_reading I b hp
    (fun i j p ↦ Q p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) i j
  simpa only [chartFrameFib_basis_eq_frame I b c p hp] using h.symm

/-- The scalar and actual fields with canonical first, corrected second and
raw second chart coefficients. No weak or completeness assertions are hidden. -/
def rawFromFields (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) : WeakW22Raw I A where
  fn := f
  gradient := G
  hessian := Q
  gradientCoeff n i p := G p (chartFrameFib I (A.centres n) p (b i))
  hessianCoeff n i j p := Q p
    (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j))
  rawSecondCoeff n i j p := Q p
    (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)) +
    G p (chartFrameFib I (A.centres n) p
      (InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j)))

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The canonical raw second coefficient enforces the actual induced Levi
equation on each full patch, for arbitrary actual scalar and tensor fields. -/
theorem rawFromFields_hasLeviHessian (F : C2Immersion (M := M) I)
    (A : WeakW22Atlas (M := M) I) (ν : Measure M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    HasLeviHessian I b F ν A (rawFromFields I b F A f G Q) := by
  intro n
  filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
  have hsource := A.patch_subset_source n hp
  apply covariant2_eq_of_chartFrame I b hsource
  intro i j
  rw [localCorrectedHessian_apply_chartFrame I b F _ _ hsource]
  let Γ := InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j)
  have hΓ := congrArg (fun ξ : TangentSpace I p →L[ℝ] ℝ ↦
    ξ (chartFrameFib I (A.centres n) p Γ)) (localCotangentField_of_frame_readings I b hsource G)
  rw [localCotangentField, chartCovector_chartFrameFib I hsource] at hΓ
  change Q p _ _ = Q p _ _ + G p (chartFrameFib I (A.centres n) p Γ) -
    basisCovector b (fun a ↦ G p (chartFrameFib I (A.centres n) p (b a))) Γ
  rw [← hΓ]
  ring

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- All semantic fields of the invariant carrier hold for the constructed
scalar/tensor limit. Measurability, weak derivatives and finite norms are proved
from the sequence, while chart reconstruction and Levi compatibility are exact. -/
theorem rawFromFields_data_of_limits (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u)
    {a : ℕ → ℕ} (ha : StrictMono a) (q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ))
    (G : M → EuclideanSpace ℝ (Fin 2)) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p) atTop (𝓝 (G p)))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k))) p) atTop (𝓝 (Q p)))
    (hs : ∀ p i j, Q p (i, j) = Q p (j, i))
    (hw : ∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I (A.centres n) q₀)
      (gradientFieldChartReading I b (A.centres n) (gradientFromVector I hE G) i)
      (rawSecondFieldChartReading I b F (A.centres n) (gradientFromVector I hE G)
        (hessianFromVector I hE Q) i j) (b i) (b j) (WeakW22Atlas.testDomain I A n)) :
    InvariantWeakW22Data I μ b rho δ hE A
      (rawFromFields I b F A q₀ (gradientFromVector I hE G) (hessianFromVector I hE Q)) := by
  have hg := gradient_vector_limit_norm_convergence I μ b hu ha G hG
  have hh := hessian_vector_limit_norm_convergence I μ b hu ha Q hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, hw, Lp.memLp q₀, ?_, ?_⟩
  · exact gradient_field_coeff_aestronglyMeasurable_of_vector_limit I μ b
      (fun k ↦ u (a k)) G hG
  · exact hessian_field_coeff_aestronglyMeasurable_of_vector_limit I μ b
      (fun k ↦ u (a k)) Q hQ
  · intro n
    filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
    exact localCotangentField_of_frame_readings I b (A.patch_subset_source n hp) _
  · intro n
    filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
    exact localCovariant2Field_of_frame_readings I b (A.patch_subset_source n hp) _
  · exact fun p v w ↦ hessianFromVector_symmetric I hE Q p (hs p) v w
  · change MemLp (fun p ↦ ‖gradientFromVector I hE G p‖) 2 (MS.mu1 I μ b rho δ)
    simpa only [funext (norm_gradientFromVector I hE G)] using hg.1
  · change MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE (hessianFromVector I hE Q))
      2 (MS.mu2 I μ b rho δ)
    simpa only [funext (hessianFromVector_HSNorm I hE Q)] using hh.1

/-- Every compatible graph Cauchy sequence converges to an actual compatible
representative. The scalar, gradient and Hessian limits are constructed, and all
weak, measurability and connection conditions of the limit are verified. -/
theorem exists_compatible_limit_of_cauchy (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ v : CompatibleWeakW22 I b F A μ rho δ hE, Tendsto u atTop (𝓝 v) := by
  obtain ⟨a, q₀, G, Q, ha, hG, hQ, hs, _, hraw, hw⟩ :=
    exists_global_scalar_and_field_weak_limits I μ b F rho δ hE hrho hpos A hu
  have hc : CauchySeq (fun k ↦ (u k).1) :=
    (compatibleSubmodule I b F A μ rho δ hE).subtypeL.uniformContinuous.comp_cauchySeq hu
  let v₀ : InvariantWeakW22T I μ b rho δ hE A :=
    ⟨rawFromFields I b F A q₀ (gradientFromVector I hE G) (hessianFromVector I hE Q),
      rawFromFields_data_of_limits I b μ F hc ha q₀ G Q hG hQ hs hw⟩
  let v : CompatibleWeakW22 I b F A μ rho δ hE :=
    ⟨v₀, rawFromFields_hasLeviHessian I b F A (MS.mu2 I μ b rho δ)
      q₀ (gradientFromVector I hE G) (hessianFromVector I hE Q)⟩
  have hg := (gradient_vector_limit_norm_convergence I μ b hc ha G hG).2.2
  have hh := (hessian_vector_limit_norm_convergence I μ b hc ha Q hQ).2.2
  have hgd (k : ℕ) :
      (fun p ↦ ‖(InvariantWeakW22T.raw I μ b (u k).1).gradient p - gradientFromVector I hE G p‖) =
        fun p ↦ ‖gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p - G p‖ :=
    funext (gradientFromVector_norm_sub I hE A (InvariantWeakW22T.raw I μ b (u k).1) G)
  have hhd (k : ℕ) : intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).hessian p - hessianFromVector I hE Q p) =
      fun p ↦ ‖hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p - Q p‖ :=
    funext (hessianFromVector_HSNorm_sub I hE A (InvariantWeakW22T.raw I μ b (u k).1) Q)
  refine ⟨v, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have heq (k : ℕ) : dist (u k) v =
      (eLpNorm (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).fn p - q₀ p)
        2 (MS.mu0 I μ b rho δ)).toReal +
      (eLpNorm (fun p ↦ ‖gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p - G p‖)
        2 (MS.mu1 I μ b rho δ)).toReal +
      (eLpNorm (fun p ↦ ‖hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p - Q p‖)
        2 (MS.mu2 I μ b rho δ)).toReal := by
    rw [dist_eq_norm]
    change ‖(u k).1 - v₀‖ = _
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    change (eLpNorm (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).fn p - q₀ p)
        2 (MS.mu0 I μ b rho δ)).toReal +
      (eLpNorm (fun p ↦ ‖(InvariantWeakW22T.raw I μ b (u k).1).gradient p -
        gradientFromVector I hE G p‖) 2 (MS.mu1 I μ b rho δ)).toReal +
      (eLpNorm (intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).hessian p - hessianFromVector I hE Q p))
        2 (MS.mu2 I μ b rho δ)).toReal = _
    rw [hgd, hhd]
  simpa only [heq, add_zero] using (hraw.add hg).add hh

/-- Completeness of the actual compatible raw carrier for a continuous
strictly positive weight; no formal completion substitutes for a weak limit. -/
theorem completeSpace_compatibleWeakW22 (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) :
    CompleteSpace (CompatibleWeakW22 I b F A μ rho δ hE) :=
  Metric.complete_of_cauchySeq_tendsto
    (fun _ hu ↦ exists_compatible_limit_of_cauchy I b μ F rho δ hE hrho hpos A hu)

/-- The separated space of actual compatible weak representatives is complete. -/
theorem completeSpace_compatibleSeparated (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) :
    CompleteSpace (SeparationQuotient (CompatibleWeakW22 I b F A μ rho δ hE)) := by
  let := completeSpace_compatibleWeakW22 I b μ F rho δ hE hrho hpos A
  infer_instance

/-- The canonical map from separated actual weak representatives into their
formal completion, preserving the exact original graph norm. -/
def separatedToCompletion (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    SeparationQuotient (CompatibleWeakW22 I b F A μ rho δ hE) →ₗᵢ[ℝ]
      UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE) := by
  let T : CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ]
      UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE) :=
    UniformSpace.Completion.toComplL
  let L := SeparationQuotient.liftCLM T (fun _ _ h ↦ (h.map T.continuous).eq)
  refine ⟨L.toLinearMap, ?_⟩
  intro x
  obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk x
  change ‖(v : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))‖ =
    ‖SeparationQuotient.mk v‖
  simp only [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]

theorem separatedToCompletion_mk (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    separatedToCompletion I b μ F rho δ hE A (SeparationQuotient.mk u) =
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) := rfl

/-- Completeness of actual weak representatives makes the canonical map
onto the whole formal completion; no additional abstract limit points remain. -/
theorem separatedToCompletion_surjective (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) :
    Function.Surjective (separatedToCompletion I b μ F rho δ hE A) := by
  let := completeSpace_compatibleSeparated I b μ F rho δ hE hrho hpos A
  let T := separatedToCompletion I b μ F rho δ hE A
  have hd : DenseRange T := UniformSpace.Completion.denseRange_coe.mono (by
    rintro _ ⟨v, rfl⟩
    exact ⟨SeparationQuotient.mk v, separatedToCompletion_mk I b μ F rho δ hE A v⟩)
  have hc : IsClosed (range T) := T.isometry.isClosedEmbedding.isClosed_range
  have hr : range T = univ := by rw [← hc.closure_eq, hd.closure_range]
  intro x
  have hx : x ∈ range T := by rw [hr]; trivial
  exact hx

/-- The formal completion is exactly the separated carrier of genuine
compatible weak representatives, by a canonical linear isometry. -/
def compatibleCompletionEquiv (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) :
    SeparationQuotient (CompatibleWeakW22 I b F A μ rho δ hE) ≃ₗᵢ[ℝ]
      UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE) :=
  LinearIsometryEquiv.ofSurjective (separatedToCompletion I b μ F rho δ hE A)
    (separatedToCompletion_surjective I b μ F rho δ hE hrho hpos A)

theorem compatibleCompletionEquiv_mk (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    compatibleCompletionEquiv I b μ F rho δ hE hrho hpos A (SeparationQuotient.mk u) =
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) := rfl

end SteklovLean.InvariantWeakLimitCarrier

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.cotangent_eq_of_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.cotangent_eq_of_chartFrame

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.covariant2_eq_of_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.covariant2_eq_of_chartFrame

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.localCotangentField_of_frame_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.localCotangentField_of_frame_readings

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.localCovariant2Field_of_frame_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.localCovariant2Field_of_frame_readings

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.rawFromFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.rawFromFields

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.rawFromFields_hasLeviHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.rawFromFields_hasLeviHessian

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.rawFromFields_data_of_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.rawFromFields_data_of_limits

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.exists_compatible_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.exists_compatible_limit_of_cauchy

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.completeSpace_compatibleWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.completeSpace_compatibleWeakW22

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.completeSpace_compatibleSeparated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.completeSpace_compatibleSeparated

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion_mk

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.separatedToCompletion_surjective

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.compatibleCompletionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.compatibleCompletionEquiv

/-- info: 'SteklovLean.InvariantWeakLimitCarrier.compatibleCompletionEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLimitCarrier.compatibleCompletionEquiv_mk

end AxiomCheck
