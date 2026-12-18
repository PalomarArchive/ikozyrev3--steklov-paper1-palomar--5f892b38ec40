module

public import SteklovLean.RiemannianLocalCorrectedHessianCompatibility
public import SteklovLean.OriginalChartPhysicalIntegration

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace SteklovLean.RiemannianPhysicalHessianOverlap
open WeakDeriv WeakCotangentRiemannian RiemannianWeakCorrectedHessianTransition
open InteriorCoordinateTransition RiemannianLocalCorrectedHessianCompatibility
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Arbitrary almost-everywhere assertions on the coordinate overlap transfer
to the actual Riemannian overlap without a measurable-predicate premise. -/
theorem ae_overlap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (x x' : M) {P : M → Prop} 
    (h : ∀ᵐ z ∂μ.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target,
        P ((extChartAt I x).symm z)) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict
      ((chartAt H x).source ∩ (chartAt H x').source), P p := by
  let T : Set E := ((extChartAt I x').symm.trans (extChartAt I x)).target
  let ν : Measure E := μ.withDensity (riemannianChartDensity I b x)
  have hdens : ∀ᵐ z ∂ν.restrict T, P ((extChartAt I x).symm z) := by
    exact ((withDensity_absolutelyContinuous μ
      (riemannianChartDensity I b x)).restrict T).ae_le h
  have hT : T ⊆ (extChartAt I x).target := ext_coord_change_target_subset x x'
  have hpull : ∀ᵐ z ∂ν.restrict T, P (chartPull I x z) := by
    filter_upwards [hdens, ae_restrict_mem (measurableSet_ext_coord_change_target
      (I := I) x x')] with z hz hzT
    rw [chartPull_eqOn x (hT hzT)]
    exact hz
  have hmapPull : ∀ᵐ p ∂Measure.map (chartPull I x) (ν.restrict T), P p :=
    (OriginalChartPhysicalIntegration.ae_map_chartPull_iff I x (ν.restrict T)
      (by filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with z hz; exact hT hz) P).2 hpull
  have hmaps : Measure.map (chartPull I x) (ν.restrict T) =
      Measure.map (extChartAt I x).symm (ν.restrict T) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_target
      (I := I) x x')] with z hz
    exact chartPull_eqOn x (hT hz)
  have hmap : ∀ᵐ p ∂Measure.map (extChartAt I x).symm (ν.restrict T), P p := by
    rw [← hmaps]
    exact hmapPull
  rw [riemannianMeasure_restrict_overlap_eq_map I μ b x x']
  simpa only [ν, T] using hmap

theorem exists_physical_overlap (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {S T : Set E} (hS : IsOpen S) (hT : IsOpen T)
    (Hsource : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x' q)
      (g i) (h i j) (b i) (b j) S)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x q)
      (g' i) (h' i j) (b i) (b j) T)
    {z0 : E} (hz0 : z0 ∈ (transition I x' x).source) (hzS : z0 ∈ S)
    (hzT : transition I x' x z0 ∈ T) :
    ∃ K : Set E, IsOpen K ∧ transition I x' x z0 ∈ K ∧ K ⊆ T ∧
      K ⊆ (transition I x' x).target ∧
    ∀ᵐ p ∂(riemannianMeasure (M := M) I mu b).restrict
      ((chartAt H x).source ∩ (chartAt H x').source),
      extChartAt I x p ∈ interior K →
        localCorrectedHessianFromChart (I := I) b x g' h' p =
          localCorrectedHessianFromChart (I := I) b x' g h p := by
  obtain ⟨K, hK, hzK, hKT, hKt, hc⟩ := RiemannianLocalCorrectedHessianCompatibility.exists_intrinsic_overlap
    mu b x x' q g g' h h' hS hT Hsource Htarget hz0 hzS hzT
  refine ⟨K, hK, hzK, hKT, hKt, ?_⟩
  apply ae_overlap I mu b x x'
  filter_upwards [hc, ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')]
    with z hz hzT
  have hr := (extChartAt I x).right_inv (ext_coord_change_target_subset x x' hzT)
  simpa only [hr] using hz

end SteklovLean.RiemannianPhysicalHessianOverlap

/-- info: 'SteklovLean.RiemannianPhysicalHessianOverlap.ae_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianOverlap.ae_overlap

/-- info: 'SteklovLean.RiemannianPhysicalHessianOverlap.exists_physical_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianOverlap.exists_physical_overlap
