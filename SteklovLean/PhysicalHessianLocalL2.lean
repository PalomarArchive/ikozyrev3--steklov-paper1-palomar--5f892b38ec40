module

public import SteklovLean.PhysicalHessianNormMeasurable
public import SteklovLean.CompactChartPhysicalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.PhysicalHessianLocalL2
open ImmersionCoordinates ImmersionPullbackMetric WeakCorrectedHessianGluing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The physical intrinsic norm of the actual corrected weak Hessian is L2
on compact chart pieces near the chart centre, for the actual Riemannian measure. -/
theorem original_weak (F : C2Immersion (M := M) I) (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M) (f : M → ℝ)
    (first : Fin 2 → E → ℝ) (second : Fin 2 → Fin 2 → E → ℝ) (S : Set E)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (first i) (second i j) (b i) (b j) S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        (∀ y ∈ K, (extChartAt I c).symm y ∈ U) →
        MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (localCorrectedHessianFromChart F b c first second))
          2 ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro g instMetric instContinuous
  obtain ⟨U, hU, hc, hlocal⟩ :=
    PhysicalHessianNormMeasurable.original_weak I F μ b hE c f first second S Hweak
  refine ⟨U, hU, hc, ?_⟩
  intro K hK hKS hKT hKU
  exact CompactChartPhysicalL2.transfer I F μ b c _ hK hKT
    (fun _ _ ↦ Real.sqrt_nonneg _) (hlocal K hK hKS hKT hKU)

end SteklovLean.PhysicalHessianLocalL2

/-- info: 'SteklovLean.PhysicalHessianLocalL2.original_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianLocalL2.original_weak
