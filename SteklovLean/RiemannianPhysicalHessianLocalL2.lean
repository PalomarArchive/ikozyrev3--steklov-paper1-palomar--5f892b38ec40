module

public import SteklovLean.RiemannianPhysicalHessianNormMeasurable
public import SteklovLean.RiemannianCompactChartPhysicalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianPhysicalHessianLocalL2
open WeakCorrectedHessianGluing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- The intrinsic norm of the actual corrected weak Hessian is L2 on compact
physical chart pieces near the centre. -/
theorem original_weak (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M) (f : M → ℝ)
    (first : Fin 2 → E → ℝ) (second : Fin 2 → Fin 2 → E → ℝ) (S : Set E)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (first i) (second i j) (b i) (b j) S) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        (∀ y ∈ K, (extChartAt I c).symm y ∈ U) →
        MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart
            (I := I) b c first second))
          2 ((Pointwise.riemannianMeasure I μ b).restrict
            ((extChartAt I c).symm '' K)) := by
  obtain ⟨U, hU, hc, hlocal⟩ :=
    RiemannianPhysicalHessianNormMeasurable.original_weak I μ b hE c f first second S Hweak
  refine ⟨U, hU, hc, ?_⟩
  intro K hK hKS hKT hKU
  exact RiemannianCompactChartPhysicalL2.transfer I μ b c _ hK hKT
    (fun _ _ ↦ Real.sqrt_nonneg _) (hlocal K hK hKS hKT hKU)

end SteklovLean.RiemannianPhysicalHessianLocalL2

/-- info: 'SteklovLean.RiemannianPhysicalHessianLocalL2.original_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianLocalL2.original_weak
