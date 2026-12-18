module

public import SteklovLean.OriginalSecondWeakPatch

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.CountableOriginalWeakPatches
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Pointwise original weak neighbourhoods yield a countable physical
interior cover carrying the same scalar and covector. Nonemptiness is only
needed to index selected centres by natural numbers. -/
theorem exists_cover (μ : Measure E) [μ.IsAddHaarMeasure] [Nonempty (I.interior M)]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hpatch : ∀ c ∈ I.interior M, ∃ r : ℝ, 0 < r ∧
      let S := Metric.ball (extChartAt I c c) r
      let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
      ∃ J : Fin 2 → Fin 2 → E → ℝ,
        IsOpen U ∧ c ∈ U ∧ U ⊆ I.interior M ∧
        (∀ p ∈ U, p ∈ (chartAt H c).source ∧ extChartAt I c p ∈ S ∧
          extChartAt I c p ∈ interior (range I)) ∧
        ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
          (InvariantFieldChartLimits.gradientFieldChartReading I b c G i)
          (J i k) (b i) (b k) S) :
    ∃ (c : ℕ → M) (r : ℕ → ℝ) (J : ℕ → Fin 2 → Fin 2 → E → ℝ),
      (∀ n, 0 < r n ∧
        let S := Metric.ball (extChartAt I (c n) (c n)) (r n)
        let U := (extChartAt I (c n)).source ∩ (extChartAt I (c n)) ⁻¹' S
        IsOpen U ∧ c n ∈ U ∧ U ⊆ I.interior M ∧
        (∀ p ∈ U, p ∈ (chartAt H (c n)).source ∧ extChartAt I (c n) p ∈ S ∧
          extChartAt I (c n) p ∈ interior (range I)) ∧
        ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
          (ClosableManifold.chartRep I (c n) f)
          (InvariantFieldChartLimits.gradientFieldChartReading I b (c n) G i)
          (J n i k) (b i) (b k) S) ∧
      ∀ p ∈ I.interior M, ∃ n, p ∈ (extChartAt I (c n)).source ∩
        (extChartAt I (c n)) ⁻¹' Metric.ball (extChartAt I (c n) (c n)) (r n) := by
  classical
  choose r hr J hJ using (fun c : I.interior M ↦ Hpatch c c.property)
  let U := fun c : I.interior M ↦ (extChartAt I (c : M)).source ∩
    (extChartAt I (c : M)) ⁻¹' Metric.ball (extChartAt I (c : M) c) (r c)
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof (I.interior M)).indexed_countable_subcover
    U (fun c ↦ (hJ c).1) (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, (hJ ⟨p, hp⟩).2.1⟩)
  refine ⟨fun n ↦ a n, fun n ↦ r (a n), fun n ↦ J (a n), fun n ↦ ⟨hr (a n), hJ (a n)⟩, ?_⟩
  intro p hp
  exact mem_iUnion.mp (ha hp)

end SteklovLean.CountableOriginalWeakPatches

/-- info: 'SteklovLean.CountableOriginalWeakPatches.exists_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CountableOriginalWeakPatches.exists_cover
