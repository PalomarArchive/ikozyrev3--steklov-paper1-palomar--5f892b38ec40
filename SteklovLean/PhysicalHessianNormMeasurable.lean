module

public import SteklovLean.PhysicalHessianNormComparison

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.PhysicalHessianNormMeasurable
open ImmersionCoordinates ImmersionPullbackMetric InducedCorrectedHessianBundle
open WeakCorrectedHessianGluing RiemannianGradient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The continuous physical Gram-Schmidt frame has continuous model readings
through the actual inverse chart. -/
theorem frame_coordinates (b : Basis (Fin 2) ℝ E) (c : M) (i : Fin 2) :
    let τ := trivializationAt E (TangentSpace I (M := M)) c
    ContinuousOn (fun y ↦ τ.continuousLinearMapAt ℝ ((extChartAt I c).symm y)
      (gramSchmidtFrameFin2 τ b i ((extChartAt I c).symm y))) (extChartAt I c).target := by
  intro τ
  have hf := continuousOn_gramSchmidtFrameFin2 τ b i
  have hc := (τ.continuousOn.comp hf (fun p hp ↦ hp)).snd
  have heq : ContinuousOn (fun p ↦ τ.continuousLinearMapAt ℝ p
      (gramSchmidtFrameFin2 τ b i p)) τ.baseSet := by
    apply hc.congr
    intro p hp
    exact τ.continuousLinearMapAt_apply_of_mem ℝ hp _
  apply heq.comp (continuousOn_extChartAt_symm c)
  intro y hy
  change (extChartAt I c).symm y ∈ (chartAt H c).source
  simpa only [extChartAt_source] using (extChartAt I c).map_target hy

/-- A model-measurable tensor gives a measurable physical Hilbert-Schmidt
reading. The orthonormal choice is eliminated using a continuous local frame. -/
theorem model_reading (F : C2Immersion (M := M) I) (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K)
    (hKT : K ⊆ (extChartAt I c).target)
    (hB : AEStronglyMeasurable B (μ.restrict K)) :
    AEStronglyMeasurable (fun y ↦ intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ chartCovariantTwoTensor F c p (B y)) ((extChartAt I c).symm y)) (μ.restrict K) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  let v := fun i y ↦ τ.continuousLinearMapAt ℝ ((extChartAt I c).symm y)
    (gramSchmidtFrameFin2 τ b i ((extChartAt I c).symm y))
  have hv (i : Fin 2) : AEStronglyMeasurable (v i) (μ.restrict K) :=
    ((frame_coordinates I b c i).mono hKT).aestronglyMeasurable hK
  have ha (i j : Fin 2) : AEStronglyMeasurable (fun y ↦ B y (v i y) (v j y)) (μ.restrict K) := by
    have hfirst : AEStronglyMeasurable (fun y ↦ B y (v i y)) (μ.restrict K) :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hB.prodMk (hv i))
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hfirst.prodMk (hv j))
  have hs : AEStronglyMeasurable (fun y ↦ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2,
      (B y (v i y) (v j y))^2)) (μ.restrict K) :=
    by
      apply Real.continuous_sqrt.comp_aestronglyMeasurable
      simp only [Fin.sum_univ_two]
      exact ((ha 0 0).pow 2).add ((ha 0 1).pow 2) |>.add
        (((ha 1 0).pow 2).add ((ha 1 1).pow 2))
  apply hs.congr
  apply ae_restrict_of_forall_mem hK
  intro y hy
  have hp : (extChartAt I c).symm y ∈ τ.baseSet := by
    change (extChartAt I c).symm y ∈ (chartAt H c).source
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  dsimp only
  rw [intrinsicHessianHilbertSchmidtNorm_eq_frame hE _ _
    (gramSchmidtOrthonormalBasisFin2 τ b hp)]
  simp only [gramSchmidtOrthonormalBasisFin2_apply, chartCovariantTwoTensor_apply, v]
  rfl

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- A locally Bochner L2 model tensor has a locally L2 physical norm reading
in model measure. Both norm measurability and the local majorant are derived. -/
theorem exists_local_L2 (F : C2Immersion (M := M) I) (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (S : Set E)
    (hB : ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
      MemLp B 2 (μ.restrict K)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        (∀ y ∈ K, (extChartAt I c).symm y ∈ U) →
        MemLp (fun y ↦ intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (fun p ↦ chartCovariantTwoTensor F c p (B y)) ((extChartAt I c).symm y)) 2 (μ.restrict K) := by
  intro g instMetric
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  obtain ⟨C, hC, U, hU, hc, hbound⟩ := PhysicalHessianNormComparison.exists_neighbourhood I F hE c
  refine ⟨U, hU, hc, ?_⟩
  intro K hK hKS hKT hKU
  have hb := hB K hK hKS hKT
  apply hb.norm.of_le_mul (model_reading I F μ b hE c B hK.measurableSet hKT hb.aestronglyMeasurable) (c := C)
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro y hy
  have hn : 0 ≤ intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ chartCovariantTwoTensor F c p (B y)) ((extChartAt I c).symm y) :=
    Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hn, norm_norm]
  exact hbound _ (hKU y hy) (B y)

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- For the actual scalar weak second family, the physical norm of its actual
local corrected Hessian is locally L2 in inverse-chart coordinates. -/
theorem original_weak (F : C2Immersion (M := M) I) (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M) (f : M → ℝ)
    (first : Fin 2 → E → ℝ) (second : Fin 2 → Fin 2 → E → ℝ) (S : Set E)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (first i) (second i j) (b i) (b j) S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        (∀ y ∈ K, (extChartAt I c).symm y ∈ U) →
        MemLp (fun y ↦ intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (localCorrectedHessianFromChart F b c first second) ((extChartAt I c).symm y))
          2 (μ.restrict K) := by
  intro g instMetric
  let B := fun y ↦ CovariantHessianTransition.correctedChartHessian
    (WeakCotangentTransition.basisCovector b (fun i ↦ first i y))
    (WeakCorrectedHessianTransition.basisBilinear b (fun i j ↦ second i j y))
    (InducedLeviChristoffelTransition.inducedLeviChristoffel F c ((extChartAt I c).symm y))
  obtain ⟨U, hU, hc, hlocal⟩ := exists_local_L2 I F μ b hE c B S
    (fun K hK hKS hKT ↦ OriginalCorrectedHessianLocalL2.tensor I F μ b c f first second hK hKS hKT Hweak)
  refine ⟨U, hU, hc, ?_⟩
  intro K hK hKS hKT hKU
  apply (hlocal K hK hKS hKT hKU).ae_eq
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro y hy
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold localCorrectedHessianFromChart localCorrectedHessian
  dsimp only
  rw [(extChartAt I c).right_inv (hKT hy)]

end SteklovLean.PhysicalHessianNormMeasurable

/-- info: 'SteklovLean.PhysicalHessianNormMeasurable.frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormMeasurable.frame_coordinates

/-- info: 'SteklovLean.PhysicalHessianNormMeasurable.model_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormMeasurable.model_reading

/-- info: 'SteklovLean.PhysicalHessianNormMeasurable.exists_local_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormMeasurable.exists_local_L2

/-- info: 'SteklovLean.PhysicalHessianNormMeasurable.original_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormMeasurable.original_weak
