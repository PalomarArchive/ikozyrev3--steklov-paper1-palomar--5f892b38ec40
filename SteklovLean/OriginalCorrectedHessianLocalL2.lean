module

public import SteklovLean.OriginalInteriorHessian
public import SteklovLean.InducedLeviCoefficientBounds
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.OriginalCorrectedHessianLocalL2
open ImmersionCoordinates WeakCotangentTransition WeakCorrectedHessianTransition
open CovariantHessianTransition InducedLeviChristoffelTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Every corrected coordinate reading is locally L2 for the actual induced
connection. Its continuity is derived from the immersion, not assumed. -/
theorem coefficient (F : C2Immersion (M := M) I) (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (c : M) (f : M → ℝ)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {S K : Set E} (hK : IsCompact K) (hKS : K ⊆ S)
    (hKT : K ⊆ (extChartAt I c).target)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (g i) (h i j) (b i) (b j) S)
    (i j : Fin 2) :
    MemLp (fun y ↦ correctedChartHessian
      (basisCovector b (fun k ↦ g k y)) (basisBilinear b (fun k l ↦ h k l y))
      (inducedLeviChristoffel F c ((extChartAt I c).symm y)) (b i) (b j))
      2 (μ.restrict K) := by
  have hc (k : Fin 2) : ContinuousOn (fun y ↦ b.coord k
      (inducedLeviChristoffel F c ((extChartAt I c).symm y) (b i) (b j))) K := by
    apply (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
    apply (InducedLeviCoefficientBounds.continuousOn_inducedLeviChristoffel_apply I F b c i j).comp
      ((continuousOn_extChartAt_symm c).mono hKT)
    intro y hy
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  have hm (k : Fin 2) := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    ((Hweak k j).2 K hK hKS).2.1 hK (hc k)
  have hsum := memLp_finsetSum (Finset.univ) (fun k _ ↦ hm k)
  have hh := ((Hweak i j).2 K hK hKS).2.2
  convert hh.sub hsum using 1
  ext y
  simp [correctedChartHessian_apply, basisBilinear_apply_basis, basisCovector_apply,
    mul_comm]

omit [BorelSpace E] in
/-- A bilinear model tensor with L2 basis readings is itself Bochner L2. -/
theorem tensor_of_readings (μ : Measure E) (b : Basis (Fin 2) ℝ E)
    (A : E → E →L[ℝ] E →L[ℝ] ℝ) (K : Set E)
    (hA : ∀ i j, MemLp (fun y ↦ A y (b i) (b j)) 2 (μ.restrict K)) :
    MemLp A 2 (μ.restrict K) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
  let T : Fin 2 → Fin 2 → E →L[ℝ] E →L[ℝ] ℝ := fun i j ↦ (b.coord i).toContinuousLinearMap.smulRight
    (b.coord j).toContinuousLinearMap
  have hm (i j : Fin 2) : MemLp (fun y ↦ A y (b i) (b j) • T i j) 2 (μ.restrict K) := by
    apply (hA i j).of_le_mul (E := E →L[ℝ] E →L[ℝ] ℝ) (f := fun y ↦ A y (b i) (b j) • T i j) (c := ‖T i j‖) ((hA i j).aestronglyMeasurable.smul_const (T i j))
    refine Filter.Eventually.of_forall ?_
    intro y
    change ‖A y (b i) (b j) • T i j‖ ≤ ‖T i j‖ * ‖A y (b i) (b j)‖
    rw [norm_smul, mul_comm]
  have hsum : MemLp (fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2, A y (b i) (b j) • T i j)
      2 (μ.restrict K) :=
    memLp_finsetSum Finset.univ (fun i _ ↦
      memLp_finsetSum Finset.univ (fun j _ ↦ hm i j))
  convert hsum using 1
  ext y v w
  have hex : A y = ∑ i : Fin 2, ∑ j : Fin 2, A y (b i) (b j) • T i j := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    fin_cases i <;> fin_cases j <;> simp [T]
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) hex

/-- The full induced-connection-corrected model tensor is locally Bochner L2,
not merely each of its scalar coordinate readings. -/
theorem tensor (F : C2Immersion (M := M) I) (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (c : M) (f : M → ℝ)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {S K : Set E} (hK : IsCompact K) (hKS : K ⊆ S)
    (hKT : K ⊆ (extChartAt I c).target)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (g i) (h i j) (b i) (b j) S) :
    MemLp (fun y ↦ correctedChartHessian
      (basisCovector b (fun k ↦ g k y)) (basisBilinear b (fun k l ↦ h k l y))
      (inducedLeviChristoffel F c ((extChartAt I c).symm y))) 2 (μ.restrict K) := by
  apply tensor_of_readings μ b
  exact coefficient I F μ b c f g h hK hKS hKT Hweak

/-- Every interior representative already constructed for the original solution
has local model Bochner L2 tensors agreeing with its physical field readings. -/
theorem of_represents [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (F : C2Immersion (M := M) I) (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : OriginalInteriorHessian.Represents I b F μ f G A) :
    ∀ p ∈ I.interior M, ∃ (c : M) (r : ℝ) (J : Fin 2 → Fin 2 → E → ℝ),
      0 < r ∧
      let S := Metric.ball (extChartAt I c c) r
      let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
      IsOpen U ∧ p ∈ U ∧ U ⊆ I.interior M ∧
      (∀ᵐ x ∂(riemannianMeasure (M := M) I μ b).restrict U,
        A x = WeakCorrectedHessianGluing.localCorrectedHessianFromChart F b c
          (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J x) ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        MemLp (fun y ↦ correctedChartHessian
          (basisCovector b (fun k ↦ InvariantFieldChartLimits.gradientFieldChartReading I b c G k y))
          (basisBilinear b (fun k l ↦ J k l y))
          (inducedLeviChristoffel F c ((extChartAt I c).symm y))) 2 (μ.restrict K) := by
  intro p hp
  obtain ⟨c, r, hr, J, hU, hpu, hUi, hdom, Hweak, hread⟩ := hA p hp
  refine ⟨c, r, J, hr, hU, hpu, hUi, hread, ?_⟩
  intro K hK hKS hKT
  exact tensor I F μ b c f _ J hK hKS hKT Hweak

end SteklovLean.OriginalCorrectedHessianLocalL2

/-- info: 'SteklovLean.OriginalCorrectedHessianLocalL2.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCorrectedHessianLocalL2.coefficient

/-- info: 'SteklovLean.OriginalCorrectedHessianLocalL2.tensor_of_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCorrectedHessianLocalL2.tensor_of_readings

/-- info: 'SteklovLean.OriginalCorrectedHessianLocalL2.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCorrectedHessianLocalL2.tensor

/-- info: 'SteklovLean.OriginalCorrectedHessianLocalL2.of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCorrectedHessianLocalL2.of_represents
