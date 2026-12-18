module

public import SteklovLean.RiemannianInteriorHessian

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianHessianPatchReading
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)


/-- The original intrinsic representative agrees physically AE with any actual
local second weak family of the same scalar and covector on its interior region. -/
theorem ae_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G i) (J i j) (b i) (b j) S)
    (W : Set M) (hWi : W ⊆ I.interior M)
    (hdom : ∀ p ∈ W, p ∈ (chartAt H c).source ∧ extChartAt I c p ∈ S ∧
      extChartAt I c p ∈ interior (range I)) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict W,
      A p = RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c
        (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J p := by
  apply LocalAECountableCover.on_set
  intro p hp
  obtain ⟨a, r, hr, K, hV, hpV, hVi, hdoma, hwa, hea⟩ := hA p (hWi hp)
  let V := (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' Metric.ball (extChartAt I a a) r
  refine ⟨V, hV, hpV, ?_⟩
  have hcompat := RiemannianPhysicalHessianRegionCompatibility.on_region I μ b a c f
    (InvariantFieldChartLimits.gradientFieldChartReading I b c G)
    (InvariantFieldChartLimits.gradientFieldChartReading I b a G) J K
    hS Metric.isOpen_ball Hweak hwa (W := W ∩ V) (fun x hx ↦
      ⟨(hdom x hx.1).1, (hdoma x hx.2).1,
        (hdom x hx.1).2.1, (hdoma x hx.2).2.1, (hdom x hx.1).2.2⟩)
  have hAr := ae_restrict_of_ae_restrict_of_subset (show W ∩ V ⊆ V from inter_subset_right) hea
  filter_upwards [hAr, hcompat] with x hax hcx
  exact hax.trans hcx

end SteklovLean.RiemannianHessianPatchReading

/-- info: 'SteklovLean.RiemannianHessianPatchReading.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHessianPatchReading.ae_eq
