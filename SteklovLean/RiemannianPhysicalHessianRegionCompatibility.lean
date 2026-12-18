module

public import SteklovLean.RiemannianPhysicalHessianOverlap
public import SteklovLean.LocalAECountableCover

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace SteklovLean.RiemannianPhysicalHessianRegionCompatibility
open WeakDeriv RiemannianWeakCorrectedHessianTransition InteriorCoordinateTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Local compatibility combines into one physical AE equality on the entire
specified interior overlap region. Countability is derived from the manifold
topology; neither equality-set nor region measurability is a premise. -/
theorem on_region (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {S T : Set E} (hS : IsOpen S) (hT : IsOpen T)
    (Hsource : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x' q)
      (g i) (h i j) (b i) (b j) S)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x q)
      (g' i) (h' i j) (b i) (b j) T)
    {W : Set M}
    (hW : ∀ p ∈ W, p ∈ (chartAt H x').source ∧ p ∈ (chartAt H x).source ∧
      extChartAt I x' p ∈ S ∧ extChartAt I x p ∈ T ∧ extChartAt I x' p ∈ interior (range I)) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I mu b).restrict W,
      localCorrectedHessianFromChart (I := I) b x g' h' p =
        localCorrectedHessianFromChart (I := I) b x' g h p := by
  apply LocalAECountableCover.on_set
  intro p hp
  obtain ⟨hpa, hpc, hpS, hpT, hpint⟩ := hW p hp
  have hpa' : p ∈ (extChartAt I x').source := by simpa only [extChartAt_source] using hpa
  have hpc' : p ∈ (extChartAt I x).source := by simpa only [extChartAt_source] using hpc
  have hinv := (extChartAt I x').left_inv hpa'
  have hpoint : transition I x' x (extChartAt I x' p) = extChartAt I x p := by
    change extChartAt I x ((extChartAt I x').symm (extChartAt I x' p)) = _
    rw [hinv]
  have hx0 : extChartAt I x' p ∈ (transition I x' x).source := by
    exact ⟨⟨(extChartAt I x').map_source hpa', by change (extChartAt I x').symm (extChartAt I x' p) ∈ (extChartAt I x).source; rwa [hinv]⟩, hpint⟩
  obtain ⟨K, hK, hzK, _, _, hc⟩ := RiemannianPhysicalHessianOverlap.exists_physical_overlap
    I mu b x x' q g g' h h' hS hT Hsource Htarget hx0 hpS (by rwa [hpoint])
  rw [hpoint] at hzK
  have hn : (extChartAt I x).source ∈ 𝓝 p := by
    simpa only [extChartAt_source] using ((chartAt H x).open_source.mem_nhds hpc)
  have hcont : ContinuousAt (extChartAt I x) p := (continuousOn_extChartAt x).continuousAt hn
  obtain ⟨V, hVK, hV, hpV⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds (hK.mem_nhds hzK))
  refine ⟨V, hV, hpV, ?_⟩
  have hsub : W ∩ V ⊆ (chartAt H x).source ∩ (chartAt H x').source :=
    fun y hy ↦ ⟨(hW y hy.1).2.1, (hW y hy.1).1⟩
  have hcr := ae_restrict_of_ae_restrict_of_subset hsub hc
  have hvr := ae_restrict_of_ae_restrict_of_subset (show W ∩ V ⊆ V from inter_subset_right)
    (ae_restrict_mem hV.measurableSet (μ := riemannianMeasure (M := M) I mu b))
  filter_upwards [hcr, hvr] with y hy hyV
  apply hy
  rw [hK.interior_eq]
  exact hVK hyV

end SteklovLean.RiemannianPhysicalHessianRegionCompatibility

/-- info: 'SteklovLean.RiemannianPhysicalHessianRegionCompatibility.on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianRegionCompatibility.on_region
