module

public import SteklovLean.PhysicalHessianLocalL2
public import SteklovLean.OriginalHessianPatchReading

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.OriginalHessianPhysicalL2
open ImmersionCoordinates ImmersionPullbackMetric WeakCorrectedHessianGluing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The SAME original glued intrinsic Hessian has physical local L2 norm on
compact interior chart pieces, using its actual original weak second data. -/
theorem on_compact (F : C2Immersion (M := M) I) (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G i) (J i j) (b i) (b j) S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    OriginalInteriorHessian.Represents I b F μ f G A →
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ ClosableManifold.chartU I c →
        (∀ y ∈ K, (extChartAt I c).symm y ∈ U) →
        MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE A)
          2 ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro g instMetric instContinuous hA
  obtain ⟨U, hU, hc, hlocal⟩ := PhysicalHessianLocalL2.original_weak I F μ b hE c f
    (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J S Hweak
  refine ⟨U, hU, hc, ?_⟩
  intro K hK hKS hKU hKP
  have hKT : K ⊆ (extChartAt I c).target := fun y hy ↦ (hKU hy).1
  let W := (extChartAt I c).symm '' K
  have hWi : W ⊆ I.interior M := by
    rintro p ⟨y, hy, rfl⟩
    apply (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c _
      ((extChartAt I c).map_target (hKT hy))).mp
    rw [(extChartAt I c).right_inv (hKT hy)]
    exact hKU hy
  have hdom : ∀ p ∈ W, p ∈ (chartAt H c).source ∧ extChartAt I c p ∈ S ∧
      extChartAt I c p ∈ interior (range I) := by
    rintro p ⟨y, hy, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
    · rw [(extChartAt I c).right_inv (hKT hy)]
      exact hKS hy
    · rw [(extChartAt I c).right_inv (hKT hy)]
      exact (hKU hy).2
  have heq := OriginalHessianPatchReading.ae_eq I b F μ f G A hA c J hS Hweak W hWi hdom
  apply (hlocal K hK hKS hKT hKP).ae_eq
  filter_upwards [heq] with p hp
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  rw [hp]

end SteklovLean.OriginalHessianPhysicalL2

/-- info: 'SteklovLean.OriginalHessianPhysicalL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalHessianPhysicalL2.on_compact
