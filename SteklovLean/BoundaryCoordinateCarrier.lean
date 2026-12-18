module

public import SteklovLean.BoundaryWeakGluing
public import SteklovLean.CoordinateSemanticToInvariantWeakW22
public import SteklovLean.CoordinateWeakHessianTrace

@[expose] public section

/-!
# Coordinates on the full atlas with interior weak tests

This adapter uses the constructed full chart-source cover, with weak identities
on chartU and weighted representative readings on the full patches. The cover
does not exclude physical boundary points. The scalar coordinate function and
the induced Levi-Hessian equation are preserved.

The input still supplies semantic coordinate D1/D2 packages with their weighted
bounds, compatibility of their first coefficients, and measurable corrected
tensor coefficients. Their construction from the paper's geometric end data,
scalar weak uniqueness, and the completed Sobolev realization remain obligations.
No full geometric Paper1 field is certified by this adapter alone.
-/

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryCoordinateCarrier

open BoundaryInteriorAtlas BoundaryWeakGluing
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open CoordinateSemanticInvariantWeakW22 CoordinateSemanticToInvariantWeakW22
open CoordinateWeakD1 CoordinateWeakHessianTrace
open WeakCotangentGluing WeakCorrectedHessianGluing
open ImmersionCoordinates ImmersionPullbackMetric ImmersionMinimalCoordinates
open InvariantWeakLaplacian IntrinsicHessianTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

section Data

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Coordinate semantics over chartU for the already constructed full cover.
There is no all-points interior-cover field. -/
structure BoundaryCoordinateSemanticPackage
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (C : CountableChartCover (M := M) I) (i : Fin 3) where
  semantic : CoordinateSemanticInvariantWeakW22Package I μ b rho δ hE F i C.centres
    (fun n ↦ ClosableManifold.chartU I (C.centres n))
  firstCoeff_eq : ∀ n a, semantic.d1.glued.coeff n a = semantic.d2.glued.firstCoeff n a
  corrected_coeff_measurable : ∀ n a c,
    AEStronglyMeasurable
      (semanticCorrectedHessianCoeff I μ b F i C.centres
        (fun n ↦ ClosableManifold.chartU I (C.centres n)) semantic n a c)
      ((MS.mu2 I μ b rho δ).restrict
        (chartPatch I (C.centres n) (ClosableManifold.chartU I (C.centres n))))

/-- Literal coordinate representatives on the full chart-source atlas. -/
def BoundaryCoordinateSemanticPackage.raw
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {F : C2Immersion (M := M) I} {C : CountableChartCover (M := M) I} {i : Fin 3}
    (T : BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i) :
    WeakW22Raw I (C.fullAtlas I) where
  fn := F.immersionCoordinate i
  gradient := T.semantic.d1.glued.field
  hessian := T.semantic.d2.glued.field
  gradientCoeff := T.semantic.d1.glued.coeff
  rawSecondCoeff := T.semantic.d2.glued.secondCoeff
  hessianCoeff := semanticCorrectedHessianCoeff I μ b F i C.centres
    (fun n ↦ ClosableManifold.chartU I (C.centres n)) T.semantic

end Data

/-- Place the semantic coordinate in the corrected raw subspace, with the
immersion's induced metric and the physical boundary retained. -/
def pullbackBoundaryCoordinateToCompatible
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (C : CountableChartCover (M := M) I) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i →
      CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro T
  refine ⟨⟨T.raw I μ b, ?_⟩, ?_⟩
  · refine
      { gradient_coeff_measurable := ?_
        hessian_coeff_measurable := ?_
        gradient_chart_reading := ?_
        hessian_chart_reading := ?_
        hessian_symmetric := T.semantic.d2.hessian_symmetric
        weak_reading := ?_
        value_mem := T.semantic.value_mem
        gradient_mem := T.semantic.d1.weakNorm_memLp
        hessian_mem := ?_ }
    · intro n a
      have h := T.semantic.d1.glued.coeff_aestronglyMeasurable n a
      rw (transparency := .default) [C.restrict_chartPatch_eq_fullAtlas I μ b (Pointwise.wt rho (2 * δ + 2)) n] at h
      exact h
    · intro n a c
      have h := T.corrected_coeff_measurable n a c
      rw (transparency := .default) [C.restrict_chartPatch_eq_fullAtlas I μ b (Pointwise.wt rho (2 * δ + 4)) n] at h
      exact h
    · intro n
      have h := T.semantic.d1.glued.chart_reading n
      rw (transparency := .default) [C.restrict_chartPatch_eq_fullAtlas I μ b (Pointwise.wt rho (2 * δ + 2)) n] at h
      exact h
    · intro n
      filter_upwards [ae_restrict_mem ((C.fullAtlas I).patch_measurable n)] with p hp
      exact (localCovariant2Field_basisReadings_eq I b (C.centres n) p hp
        (T.semantic.d2.glued.field p)).symm
    · intro n a c
      change WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) (F.immersionCoordinate i))
        (fun z ↦ T.semantic.d1.glued.coeff n a ((extChartAt I (C.centres n)).symm z))
        (fun z ↦ T.semantic.d2.glued.secondCoeff n a c
          ((extChartAt I (C.centres n)).symm z)) (b a) (b c)
        (WeakW22Atlas.testDomain I (C.fullAtlas I) n)
      rw [C.testDomain_fullAtlas I n, T.firstCoeff_eq n a]
      exact T.semantic.d2.weak_reading n a c
    · convert (T.semantic.toInvariantPackage I μ b).hessianInvariant_mem using 1
      all_goals rfl
  · apply (hasLeviHessian_iff_interior I μ b C F (Pointwise.wt rho (2 * δ + 4))
      (T.raw I μ b)).mpr
    intro n
    rw [C.interiorPatch_eq_chartPatch I n]
    change ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict
      (chartPatch I (C.centres n) (ClosableManifold.chartU I (C.centres n))),
      T.semantic.d2.glued.field p = localCorrectedHessian F b (C.centres n)
        (T.semantic.d1.glued.coeff n) (T.semantic.d2.glued.secondCoeff n) p
    have hf : T.semantic.d1.glued.coeff n = T.semantic.d2.glued.firstCoeff n :=
      funext (T.firstCoeff_eq n)
    rw [hf]
    exact T.semantic.d2.glued.chart_reading n

/-- The new representative keeps the actual ambient-coordinate restriction as
its scalar function on the whole manifold. -/
theorem pullbackBoundaryCoordinate_fn
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (C : CountableChartCover (M := M) I) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ T : BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i,
      (InvariantWeakW22T.raw I μ b
        (pullbackBoundaryCoordinateToCompatible I μ b rho δ hE F C i T).val).fn =
          F.immersionCoordinate i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro T
  rfl

/-- Minimality annihilates the new coordinate representative under the bounded
trace map on the Levi-compatible raw carrier. -/
theorem pullbackBoundaryCoordinate_trace_zero_of_minimal
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (C : CountableChartCover (M := M) I) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ T : BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i,
      IsMinimalImmersion F hE →
      compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE
        (pullbackBoundaryCoordinateToCompatible I μ b rho δ hE F C i T) = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro T hminimal
  let u := (pullbackBoundaryCoordinateToCompatible I μ b rho δ hE F C i T).val
  have hzeroPullback := semanticHessianTrace_ae_eq_zero_of_minimal I μ b T.semantic hminimal
  have hzero : weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u)
      =ᵐ[MS.mu2 I μ b rho δ] 0 := by
    filter_upwards [hzeroPullback] with p hp
    exact hp
  let ht := invariantWeakTrace_memLp_two I μ b rho δ hE (C.fullAtlas I) u
  have hzeroShift :
      weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u)
        =ᵐ[MS.mu0 I μ b rho (δ + 2)] 0 := by
    rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ]
    exact hzero
  let ht' := ht
  rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht'
  change ht'.toLp _ = 0
  let hz : MemLp (0 : M → ℝ) 2 (MS.mu0 I μ b rho (δ + 2)) := MemLp.zero
  calc
    ht'.toLp _ = hz.toLp 0 := MemLp.toLp_congr ht' hz hzeroShift
    _ = 0 := MemLp.toLp_zero hz

/-- info: 'SteklovLean.BoundaryCoordinateCarrier.BoundaryCoordinateSemanticPackage.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BoundaryCoordinateSemanticPackage.raw

/-- info: 'SteklovLean.BoundaryCoordinateCarrier.pullbackBoundaryCoordinateToCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullbackBoundaryCoordinateToCompatible

/-- info: 'SteklovLean.BoundaryCoordinateCarrier.pullbackBoundaryCoordinate_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullbackBoundaryCoordinate_fn

/-- info: 'SteklovLean.BoundaryCoordinateCarrier.pullbackBoundaryCoordinate_trace_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullbackBoundaryCoordinate_trace_zero_of_minimal

end SteklovLean.BoundaryCoordinateCarrier
