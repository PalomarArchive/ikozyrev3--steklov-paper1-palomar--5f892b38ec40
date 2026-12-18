module

public import SteklovLean.BoundaryWeakUniqueness

@[expose] public section

/-! # C1 and scalar a.e. pullback through the original physical chart -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.PhysicalChartC1Pullback
open ClosableManifold BoundaryWeakUniqueness BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (c : M) (w : M → ℝ≥0∞)

omit [T2Space M] in
/-- A genuine C1 chart representative pulls back to the actual manifold
with a.e. equality in its original weighted physical measure. -/
theorem pullback {U : Set E} (hU : IsOpen U) (hUD : U ⊆ chartU I c)
    {s : M → ℝ} {r : E → ℝ} (hr : ContDiffOn ℝ 1 r U)
    (he : chartRep I c s =ᵐ[μ.restrict U] r) :
    let S := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U
    IsOpen S ∧ S ⊆ I.interior M ∧ ContMDiffOn I 𝓘(ℝ, ℝ) 1 (r ∘ extChartAt I c) S ∧
      ∀ᵐ q ∂(Pointwise.riemannianMeasure I μ b).withDensity w,
        q ∈ S → s q = r (extChartAt I c q) := by
  intro S
  have hS : IsOpen S := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) hU
  refine ⟨hS, ?_, ?_, ?_⟩
  · rintro q ⟨hqs, hqU⟩
    exact (mem_chartU_iff_isInteriorPoint I c q hqs).mp (hUD hqU)
  · have hchart : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I c) S :=
      (contMDiffOn_extChartAt (I := I) (n := 1) (x := c)).mono
        (by simpa only [S, extChartAt_source] using
          (inter_subset_left : (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U ⊆ _))
    exact hr.contMDiffOn.comp hchart (fun q hq ↦ hq.2)
  · have heall := (ae_restrict_iff' hU.measurableSet).mp he
    have H : ∀ᵐ q ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (extChartAt I c).source, q ∈ S → s q = r (extChartAt I c q) := by
      apply ae_weighted_source_of_ae_interior_chart I μ b c w
      filter_upwards [heall] with y hy hyC hyS
      have hinv := (extChartAt I c).right_inv hyC.1
      have hyU : y ∈ U := by
        have H := hyS.2
        change extChartAt I c ((extChartAt I c).symm y) ∈ U at H
        rwa [hinv] at H
      have hyread := hy hyU
      rw [chartRep_eq_of_mem I c s hyC] at hyread
      simpa only [chartPull, hinv] using hyread
    have H' := (ae_restrict_iff' (isOpen_extChartAt_source c).measurableSet).mp H
    filter_upwards [H'] with q hq hqS
    exact hq hqS.1 hqS

end SteklovLean.PhysicalChartC1Pullback

/-- info: 'SteklovLean.PhysicalChartC1Pullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalChartC1Pullback.pullback
