module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CoordinateSemanticInvariantWeakW22
public import SteklovLean.InvariantWeakW22

@[expose] public section

/-!
# Semantic coordinate packages as invariant weak representatives

This module supplies the source-shaped atlas data that the earlier semantic coordinate package
deliberately did not retain, separates raw second weak derivatives from corrected intrinsic
Hessian coefficients, and constructs the canonical invariant weak representative.  No density,
completion equivalence, or Laplace-operator statement is made.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SteklovLean.CoordinateSemanticToInvariantWeakW22

open SteklovLean.GenuineWeakW22
open SteklovLean.InvariantWeakW22
open SteklovLean.CoordinateWeakD1
open SteklovLean.CoordinateWeakD2
open SteklovLean.CoordinateInvariantWeakW22
open SteklovLean.CoordinateSemanticInvariantWeakW22
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCorrectedHessianGluing
open SteklovLean.ImmersionCoordinates
open SteklovLean.RiemannianGradient
open SteklovLean.IntrinsicChartNorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Corrected intrinsic Hessian coefficient: the actual tensor read on the genuine chart frame.
This is not the raw weak second derivative. -/
def semanticCorrectedHessianCoeff (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V)
    (n : ℕ) (a c : Fin 2) (p : M) : ℝ :=
  S.d2.glued.field p
    (SteklovLean.chartFrameFib I (centres n) p (b a))
    (SteklovLean.chartFrameFib I (centres n) p (b c))

/-- Reading an intrinsic bilinear tensor on a genuine chart frame and reconstructing it with
the inverse coordinate map returns the original tensor. -/
theorem localCovariant2Field_basisReadings_eq
    (centre p : M) (hp : p ∈ (extChartAt I centre).source)
    (Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    localCovariant2Field I b centre
      (fun a c q ↦ Q
        (SteklovLean.chartFrameFib I centre p (b a))
        (SteklovLean.chartFrameFib I centre p (b c))) p = Q := by
  have hpChart : p ∈ (chartAt H centre).source := by
    simpa only [extChartAt_source] using hp
  let tau := trivializationAt E (TangentSpace I (M := M)) centre
  let tb : Module.Basis (Fin 2) ℝ (TangentSpace I p) := frameBasis tau b hpChart
  apply ContinuousLinearMap.coe_injective
  apply tb.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply tb.ext
  intro c
  rw [frameBasis_apply tau b hpChart, frameBasis_apply tau b hpChart]
  dsimp only [tau]
  change localCovariant2Field I b centre
      (fun a c q ↦ Q
        (SteklovLean.chartFrameFib I centre p (b a))
        (SteklovLean.chartFrameFib I centre p (b c))) p
      (frame (trivializationAt E (TangentSpace I (M := M)) centre) b a p)
      (frame (trivializationAt E (TangentSpace I (M := M)) centre) b c p) = _
  rw [localCovariant2Field_frame_reading I b hp
    (fun a c q ↦ Q (SteklovLean.chartFrameFib I centre p (b a))
      (SteklovLean.chartFrameFib I centre p (b c))) a c]
  rw [ChartDeriv.frame_eq_chartFrame I b a hpChart,
    ChartDeriv.frame_eq_chartFrame I b c hpChart]
  rfl

/-- The model patch of the atlas built from `V` is literally `V`; no full-chart-target
replacement is made. -/
theorem coordinateWeakAtlas_modelPatch_eq (centres : ℕ → M) (V : ℕ → Set E)
    (hV : ∀ n, IsOpen (V n))
    (hVsub : ∀ n, V n ⊆ ClosableManifold.chartU I (centres n))
    (hcover : ∀ p, ∃ n, p ∈ chartPatch I (centres n) (V n)) (n : ℕ) :
    WeakW22Atlas.modelPatch I (coordinateWeakAtlas I centres V hV hcover) n = V n := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.2
  · intro hz
    have hzt : z ∈ (extChartAt I (centres n)).target := (hVsub n hz).1
    refine ⟨(extChartAt I (centres n)).symm z, ?_, (extChartAt I (centres n)).right_inv hzt⟩
    refine ⟨(extChartAt I (centres n)).map_target hzt, ?_⟩
    change extChartAt I (centres n) ((extChartAt I (centres n)).symm z) ∈ V n
    rw [(extChartAt I (centres n)).right_inv hzt]
    exact hz

/-- The minimal source enrichment lost when the semantic package was first projected away from
its construction.  The only analytic datum not already in `S` is measurability of the displayed
corrected scalar coefficient; it is not a Sobolev-membership or adapter conclusion. -/
structure EnrichedCoordinateSemanticPackage
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) where
  semantic : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V
  hV : ∀ n, IsOpen (V n)
  hVsub : ∀ n, V n ⊆ ClosableManifold.chartU I (centres n)
  hcover : ∀ p, ∃ n, p ∈ chartPatch I (centres n) (V n)
  firstCoeff_eq : ∀ n a,
    semantic.d1.glued.coeff n a = semantic.d2.glued.firstCoeff n a
  corrected_coeff_measurable : ∀ n a c,
    AEStronglyMeasurable
      (semanticCorrectedHessianCoeff I mu b F i centres V semantic n a c)
      ((MS.mu2 I mu b rho delta).restrict (chartPatch I (centres n) (V n)))

/-- Canonical pullback-metric specialization of the enriched semantic package.  This alias makes
the geometric metric choice part of the source type instead of asking for an equality with an
arbitrary ambient `RiemannianBundle`. -/
abbrev PullbackEnrichedCoordinateSemanticPackage
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) :=
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  EnrichedCoordinateSemanticPackage I mu b rho delta hE F i centres V

/-- The raw weak representative associated to an enriched semantic coordinate package. -/
noncomputable def EnrichedCoordinateSemanticPackage.raw
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {F : C2Immersion (M := M) I} {i : Fin 3} {centres : ℕ → M} {V : ℕ → Set E}
    (T : EnrichedCoordinateSemanticPackage I mu b rho delta hE F i centres V) :
    WeakW22Raw I (coordinateWeakAtlas I centres V T.hV T.hcover) where
  fn := F.immersionCoordinate i
  gradient := T.semantic.d1.glued.field
  hessian := T.semantic.d2.glued.field
  gradientCoeff := T.semantic.d1.glued.coeff
  rawSecondCoeff := T.semantic.d2.glued.secondCoeff
  hessianCoeff := semanticCorrectedHessianCoeff I mu b F i centres V T.semantic

/-- Shared atlas enrichment for all three ambient coordinate functions. -/
structure EnrichedCoordinateSemanticTriple
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (centres : ℕ → M) (V : ℕ → Set E) where
  semantic : ∀ i : Fin 3,
    CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V
  hV : ∀ n, IsOpen (V n)
  hVsub : ∀ n, V n ⊆ ClosableManifold.chartU I (centres n)
  hcover : ∀ p, ∃ n, p ∈ chartPatch I (centres n) (V n)
  firstCoeff_eq : ∀ i n a,
    (semantic i).d1.glued.coeff n a = (semantic i).d2.glued.firstCoeff n a
  corrected_coeff_measurable : ∀ i n a c,
    AEStronglyMeasurable
      (semanticCorrectedHessianCoeff I mu b F i centres V (semantic i) n a c)
      ((MS.mu2 I mu b rho delta).restrict (chartPatch I (centres n) (V n)))

/-- Premise-free adapter in the canonical induced metric.  Source and target are specialized by
the same local instance, so no equality with an arbitrary ambient metric and no endpoint Sobolev
membership are assumed. -/
noncomputable def pullbackSemanticToInvariantWeakW22
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3) (centres : ℕ → M) (V : ℕ → Set E) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (T : EnrichedCoordinateSemanticPackage I mu b rho delta hE F i centres V) →
      InvariantWeakW22T I mu b rho delta hE
        (coordinateWeakAtlas I centres V T.hV T.hcover) := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  change (T : EnrichedCoordinateSemanticPackage I mu b rho delta hE F i centres V) →
    InvariantWeakW22T I mu b rho delta hE
      (coordinateWeakAtlas I centres V T.hV T.hcover)
  intro T
  refine ⟨T.raw I mu b, ?_⟩
  refine
    { gradient_coeff_measurable := fun n a ↦
        T.semantic.d1.glued.coeff_aestronglyMeasurable n a
      hessian_coeff_measurable := T.corrected_coeff_measurable
      gradient_chart_reading := ?_
      hessian_chart_reading := ?_
      hessian_symmetric := T.semantic.d2.hessian_symmetric
      weak_reading := ?_
      value_mem := T.semantic.value_mem
      gradient_mem := T.semantic.d1.weakNorm_memLp
      hessian_mem := ?_ }
  · intro n
    change ∀ᵐ p ∂(MS.mu1 I mu b rho delta).restrict (chartPatch I (centres n) (V n)),
      T.semantic.d1.glued.field p =
        localCotangentField I b (centres n) (T.semantic.d1.glued.coeff n) p
    simpa only [localCotangentField] using T.semantic.d1.glued.chart_reading n
  · intro n
    filter_upwards [ae_restrict_mem
      ((isOpen_extChartAt_preimage' (centres n) (T.hV n)).measurableSet)] with p hp
    exact (localCovariant2Field_basisReadings_eq I b (centres n) p hp.1
      (T.semantic.d2.glued.field p)).symm
  · intro n a c
    unfold gradientCoeffChartReading rawSecondChartReading
    change WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) (F.immersionCoordinate i))
      (fun z ↦ T.semantic.d1.glued.coeff n a ((extChartAt I (centres n)).symm z))
      (fun z ↦ T.semantic.d2.glued.secondCoeff n a c
        ((extChartAt I (centres n)).symm z)) (b a) (b c)
      (WeakW22Atlas.testDomain I (coordinateWeakAtlas I centres V T.hV T.hcover) n)
    rw [WeakW22Atlas.testDomain,
      coordinateWeakAtlas_modelPatch_eq I centres V T.hV T.hVsub T.hcover n,
      T.firstCoeff_eq n a]
    exact (T.semantic.d2.weak_reading n a c).restrict interior_subset
  · convert (T.semantic.toInvariantPackage I mu b).hessianInvariant_mem using 1
    all_goals rfl

/-- The same canonical adapter applied simultaneously to all three ambient coordinates. -/
noncomputable def pullbackSemanticTripleToInvariantWeakW22
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (centres : ℕ → M) (V : ℕ → Set E) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (T : EnrichedCoordinateSemanticTriple I mu b rho delta hE F centres V) →
      Fin 3 → InvariantWeakW22T I mu b rho delta hE
        (coordinateWeakAtlas I centres V T.hV T.hcover) := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  change (T : EnrichedCoordinateSemanticTriple I mu b rho delta hE F centres V) →
    Fin 3 → InvariantWeakW22T I mu b rho delta hE
      (coordinateWeakAtlas I centres V T.hV T.hcover)
  intro T i
  let Ti : EnrichedCoordinateSemanticPackage I mu b rho delta hE F i centres V :=
    { semantic := T.semantic i
      hV := T.hV
      hVsub := T.hVsub
      hcover := T.hcover
      firstCoeff_eq := T.firstCoeff_eq i
      corrected_coeff_measurable := T.corrected_coeff_measurable i }
  exact pullbackSemanticToInvariantWeakW22 I mu b rho delta hE F i centres V Ti

end SteklovLean.CoordinateSemanticToInvariantWeakW22

section AxiomCheck

/-- info: 'SteklovLean.CoordinateSemanticToInvariantWeakW22.localCovariant2Field_basisReadings_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticToInvariantWeakW22.localCovariant2Field_basisReadings_eq

/-- info: 'SteklovLean.CoordinateSemanticToInvariantWeakW22.coordinateWeakAtlas_modelPatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticToInvariantWeakW22.coordinateWeakAtlas_modelPatch_eq

/-- info: 'SteklovLean.CoordinateSemanticToInvariantWeakW22.pullbackSemanticToInvariantWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticToInvariantWeakW22.pullbackSemanticToInvariantWeakW22

/-- info: 'SteklovLean.CoordinateSemanticToInvariantWeakW22.pullbackSemanticTripleToInvariantWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticToInvariantWeakW22.pullbackSemanticTripleToInvariantWeakW22

end AxiomCheck
