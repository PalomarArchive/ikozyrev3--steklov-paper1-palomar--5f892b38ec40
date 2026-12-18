module

public import SteklovLean.OriginalChartPhysicalIntegration
public import SteklovLean.OriginalCoordinateLoadL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.CompactChartPhysicalL2
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartFlux
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate L2 of a nonnegative physical scalar on a compact chart set
transfers to the actual Riemannian measure, without assuming physical measurability. -/
theorem transfer (F : C2Immersion (M := M) I) (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (c : M) (h : M → ℝ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hn : ∀ p ∈ (extChartAt I c).symm '' K, 0 ≤ h p)
    (hh : MemLp (fun y ↦ h ((extChartAt I c).symm y)) 2 (μ.restrict K)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    MemLp h 2 ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro g instMetric instContinuous
  let P := (extChartAt I c).symm '' K
  have hP : IsCompact P := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hPs : P ⊆ (chartAt H c).source := by
    rintro p ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  have hmem (y : E) (hy : y ∈ (extChartAt I c).target) :
      (extChartAt I c).symm y ∈ P ↔ y ∈ K := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have he := congrArg (extChartAt I c) heq
      rw [(extChartAt I c).right_inv (hKT hz), (extChartAt I c).right_inv hy] at he
      exact he ▸ hz
    · intro hyK
      exact ⟨y, hyK, rfl⟩
  have ha : Integrable (fun y ↦ area F b c ((extChartAt I c).symm y) *
      (h ((extChartAt I c).symm y))^2) (μ.restrict K) := by
    have hi := IntegrableOn.mul_continuousOn hh.integrable_sq
      (OriginalCoordinateLoadL2.area_continuous b F c hKT) hK
    simpa only [IntegrableOn, mul_comm] using hi
  have hind : Integrable (K.indicator (fun y ↦ area F b c ((extChartAt I c).symm y) *
      (h ((extChartAt I c).symm y))^2)) μ := (integrable_indicator_iff hK.measurableSet).mpr ha
  have harea : Integrable (fun y ↦ area F b c ((extChartAt I c).symm y) *
      P.indicator (fun p ↦ (h p)^2) ((extChartAt I c).symm y))
      (μ.restrict (extChartAt I c).target) := by
    apply hind.restrict.congr
    apply ae_restrict_of_forall_mem (measurableSet_extChartAt_target c)
    intro y hy
    by_cases hyK : y ∈ K
    · simp only [indicator_of_mem hyK, indicator_of_mem ((hmem y hy).mpr hyK)]
    · simp only [indicator_of_notMem hyK,
        indicator_of_notMem (fun hp ↦ hyK ((hmem y hy).mp hp)), mul_zero]
  have hi := (OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F
    (P.indicator (fun p ↦ (h p)^2))).1.mpr harea
  have hs := (integrable_indicator_iff hP.measurableSet).mp hi
  change Integrable (fun p ↦ (h p)^2)
    (((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source).restrict P) at hs
  rw [Measure.restrict_restrict hP.measurableSet, inter_eq_left.mpr hPs] at hs
  have hm : AEStronglyMeasurable h ((Pointwise.riemannianMeasure I μ b).restrict P) := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hs.1).congr
    apply ae_restrict_of_forall_mem hP.measurableSet
    intro p hp
    exact Real.sqrt_sq (hn p hp)
  exact (memLp_two_iff_integrable_sq hm).mpr hs

/-- Signed coordinate L2 transfers to physical L2 and hence physical
measurability, with no a priori measurable physical representative. -/
theorem transfer_signed (F : C2Immersion (M := M) I) (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (c : M) (h : M → ℝ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hh : MemLp (fun y ↦ h ((extChartAt I c).symm y)) 2 (μ.restrict K)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    MemLp h 2 ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro g instMetric instContinuous
  let P := (extChartAt I c).symm '' K
  have hP : IsCompact P := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hPs : P ⊆ (chartAt H c).source := by
    rintro p ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  have hmem (y : E) (hy : y ∈ (extChartAt I c).target) :
      (extChartAt I c).symm y ∈ P ↔ y ∈ K := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have he := congrArg (extChartAt I c) heq
      rw [(extChartAt I c).right_inv (hKT hz), (extChartAt I c).right_inv hy] at he
      exact he ▸ hz
    · intro hyK
      exact ⟨y, hyK, rfl⟩
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have ha : Integrable (fun y ↦ area F b c ((extChartAt I c).symm y) *
      h ((extChartAt I c).symm y)) (μ.restrict K) := by
    have hi := IntegrableOn.mul_continuousOn (hh.integrable (by norm_num))
      (OriginalCoordinateLoadL2.area_continuous b F c hKT) hK
    simpa only [IntegrableOn, mul_comm] using hi
  have hind : Integrable (K.indicator (fun y ↦ area F b c ((extChartAt I c).symm y) *
      h ((extChartAt I c).symm y))) μ := (integrable_indicator_iff hK.measurableSet).mpr ha
  have harea : Integrable (fun y ↦ area F b c ((extChartAt I c).symm y) *
      P.indicator (fun p ↦ h p) ((extChartAt I c).symm y))
      (μ.restrict (extChartAt I c).target) := by
    apply hind.restrict.congr
    apply ae_restrict_of_forall_mem (measurableSet_extChartAt_target c)
    intro y hy
    by_cases hyK : y ∈ K
    · simp only [indicator_of_mem hyK, indicator_of_mem ((hmem y hy).mpr hyK)]
    · simp only [indicator_of_notMem hyK,
        indicator_of_notMem (fun hp ↦ hyK ((hmem y hy).mp hp)), mul_zero]
  have hi := (OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F
    (P.indicator (fun p ↦ h p))).1.mpr harea
  have hs := (integrable_indicator_iff hP.measurableSet).mp hi
  change Integrable (fun p ↦ h p)
    (((Pointwise.riemannianMeasure I μ b).restrict (chartAt H c).source).restrict P) at hs
  rw [Measure.restrict_restrict hP.measurableSet, inter_eq_left.mpr hPs] at hs
  have hnorm := transfer I F μ b c (fun p ↦ ‖h p‖) hK hKT
    (fun _ _ ↦ norm_nonneg _) hh.norm
  exact (memLp_norm_iff hs.aestronglyMeasurable).mp hnorm

end SteklovLean.CompactChartPhysicalL2

/-- info: 'SteklovLean.CompactChartPhysicalL2.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartPhysicalL2.transfer

/-- info: 'SteklovLean.CompactChartPhysicalL2.transfer_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartPhysicalL2.transfer_signed
