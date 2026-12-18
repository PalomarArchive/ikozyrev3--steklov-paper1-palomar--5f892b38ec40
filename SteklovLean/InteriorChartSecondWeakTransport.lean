module

public import SteklovLean.InteriorCoordinateTransition
public import SteklovLean.LocalWeakSecondChainUnoriented

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold
namespace SteklovLean.InteriorChartSecondWeakTransport
open WeakDeriv InteriorCoordinateTransition LocalWeakChainRule LocalWeakSecondChain
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

/-- Actual local second weak data of a scalar in one manifold chart give
second weak data for the same scalar in the other chart near every interior
overlap point. Neither a target weak graph nor an orientation premise is assumed. -/
theorem exists_target_region (a c : M) (f : M → ℝ)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {S : Set E} (hS : IsOpen S)
    (H : ∀ i k, HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I a f)
      (g i) (h i k) (b i) (b k) S)
    {x : E} (hx : x ∈ (transition I a c).source) (hxS : x ∈ S) :
    ∃ V : Set E, IsOpen V ∧ transition I a c x ∈ V ∧ V ⊆ (transition I a c).target ∧
      ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
        (inverseFirst b (transition I a c) g v)
        (inverseSecond b (transition I a c) g h v w) v w V := by
  let t := (transition I a c).restrOpen S hS
  have ht := regularity I a c
  have hfirst : ContDiffOn ℝ 2 t t.source := ht.1.mono inter_subset_left
  have hsecond : ContDiffOn ℝ 2 t.symm t.target := ht.2.mono inter_subset_left
  have hsource (i k : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I a f) (g i) (h i k) (b i) (b k) t.source :=
    (H i k).restrict inter_subset_right
  obtain ⟨U, hU, hxU, hUt, hgraph⟩ := LocalWeakSecondChainUnoriented.exists_neighbourhood
    μ μ b t hfirst hsecond (ClosableManifold.chartRep I a f) g h hsource ⟨hx, hxS⟩
  let r := t.restrOpen U hU
  have hV : r.target ⊆ (transition I a c).target := fun y hy ↦ hy.1.1
  refine ⟨r.target, r.open_target, r.map_source ⟨⟨hx, hxS⟩, hxU⟩, hV, ?_⟩
  intro v w
  exact (hgraph v w).congr_on (fun y hy ↦ scalar_eq I a c f (hV hy))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end SteklovLean.InteriorChartSecondWeakTransport

/-- info: 'SteklovLean.InteriorChartSecondWeakTransport.exists_target_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartSecondWeakTransport.exists_target_region
