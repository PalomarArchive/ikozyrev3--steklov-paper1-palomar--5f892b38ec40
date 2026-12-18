module

public import SteklovLean.RiemannianHessianPatchReading

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianHessianBoundaryAgreement
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)


open WeakCorrectedHessianGluing
/-- Interior weak compatibility extends almost everywhere across a boundary
compact because the physical boundary has zero Riemannian measure. -/
theorem ae_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G i) (J i j) (b i) (b j) S)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hKS : K ∩ interior (range I) ⊆ S) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K),
      A p = RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c
        (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J p := by
  let ν := Pointwise.riemannianMeasure (M := M) I μ b
  let P : Set M := (extChartAt I c).symm '' K
  have hPi : ∀ᵐ p ∂ν, p ∈ I.interior M := by
    simpa [ModelWithCorners.interior, ν] using (BoundaryInteriorAtlas.ae_isInteriorPoint (M := M) I μ b (fun _ ↦ 1))
  have hdom : ∀ p ∈ P ∩ I.interior M, p ∈ (chartAt H c).source ∧
      extChartAt I c p ∈ S ∧ extChartAt I c p ∈ interior (range I) := by
    rintro p ⟨⟨y, hy, rfl⟩, hpi⟩
    have hp := (extChartAt I c).map_target (hKT hy)
    have hU := (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c _ hp).mpr hpi
    rw [(extChartAt I c).right_inv (hKT hy)] at hU ⊢
    exact ⟨by simpa only [extChartAt_source] using hp, hKS ⟨hy, hU.2⟩, hU.2⟩
  have he := RiemannianHessianPatchReading.ae_eq I b μ f G A hA c J hS Hweak
    (P ∩ I.interior M) inter_subset_right hdom
  have hPcompact : IsCompact P := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hKT)
  have hν : ν.restrict (I.interior M) = ν := Measure.restrict_eq_self_of_ae_mem hPi
  have hm : ν.restrict (P ∩ I.interior M) = ν.restrict P := by
    rw [← Measure.restrict_restrict hPcompact.measurableSet, hν]
  change ∀ᵐ p ∂ν.restrict (P ∩ I.interior M), _ at he
  rw [hm] at he
  exact he


/-- Whole-boundary-compact physical L2 transfers to the SAME glued intrinsic representative. -/
theorem norm_L2 (μ : Measure E) [μ.IsAddHaarMeasure] (hE : Module.finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G i) (J i j) (b i) (b j) S)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hKS : K ∩ interior (range I) ⊆ S)
    (hL : MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c
        (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J)) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) :
    MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE A) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  have he := ae_eq I b μ f G A hA c J hS Hweak hK hKT hKS
  apply hL.ae_eq
  filter_upwards [he] with p hp
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  rw [hp]

end SteklovLean.RiemannianHessianBoundaryAgreement

/-- info: 'SteklovLean.RiemannianHessianBoundaryAgreement.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHessianBoundaryAgreement.ae_eq

/-- info: 'SteklovLean.RiemannianHessianBoundaryAgreement.norm_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHessianBoundaryAgreement.norm_L2
