module

public import SteklovLean.BoundaryChartTransitionJet
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-! Uniform retention of one-sided families in actual original chart overlaps.
Only relative continuity at the base point is required. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric Manifold
open scoped Topology ContDiff
namespace SteklovLean.BoundaryFamilyOverlap

/-- A relative neighborhood gives one radius for all nearby parameters and
nonpositive times. The full open rectangle still lies in the parameter domain. -/
theorem exists_old_side_rectangle {P Y : Type*} [PseudoMetricSpace P] [TopologicalSpace Y]
    {f : P × ℝ → Y} {W : Set (P × ℝ)} {O : Set Y} {x₀ : P}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hf : ContinuousWithinAt f (W ∩ (univ ×ˢ Iic 0)) (x₀,0))
    (hO : IsOpen O) (hb : f (x₀,0) ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ×ˢ Ioo (-r) r ⊆ W ∧
      MapsTo f (ball x₀ r ×ˢ Ioc (-r) 0) O := by
  have hm : f ⁻¹' O ∈ 𝓝[W ∩ (univ ×ˢ Iic 0)] (x₀,0) := hf (hO.mem_nhds hb)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hm
  obtain ⟨ρ, hρ, hw⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
  let r := min δ ρ
  have hr : 0 < r := lt_min hδ hρ
  have hball : ball x₀ r ×ˢ Ioo (-r) r ⊆ ball (x₀,(0 : ℝ)) r := by
    intro p hp
    rw [← ball_prod_same]
    refine ⟨hp.1, ?_⟩
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hp.2
  have hsub : ball x₀ r ×ˢ Ioo (-r) r ⊆ W :=
    fun p hp => hw (ball_subset_ball (min_le_right _ _) (hball hp))
  refine ⟨r, hr, hsub, ?_⟩
  intro p hp
  have hp' : p ∈ ball x₀ r ×ˢ Ioo (-r) r := ⟨hp.1, hp.2.1, lt_of_le_of_lt hp.2.2 hr⟩
  exact hd ⟨ball_subset_ball (min_le_left _ _) (hball hp'), hsub hp', mem_univ _, hp.2.2⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- Original manifold overlap membership yields the actual coordinate-change domain. -/
theorem chart_mem_domain (c d p : M)
    (hc : p ∈ (extChartAt I c).source) (hd : p ∈ (extChartAt I d).source) :
    extChartAt I c p ∈ BoundaryChartTransitionJet.domain I d c := by
  change extChartAt I c p ∈ (extChartAt I c).target ∧
    (extChartAt I c).symm (extChartAt I c p) ∈ (extChartAt I d).source
  exact ⟨(extChartAt I c).map_source hc, by rwa [(extChartAt I c).left_inv hc]⟩

/-- Two original manifold families are retained in the same actual chart
overlap uniformly. No overlap retention of either family is assumed. -/
theorem exists_common_chart_overlap {P : Type*} [PseudoMetricSpace P]
    (c d : M) {α β : P × ℝ → M} {W : Set (P × ℝ)} {x₀ : P}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hα : ContinuousWithinAt α (W ∩ (univ ×ˢ Iic 0)) (x₀,0))
    (hβ : ContinuousWithinAt β (W ∩ (univ ×ˢ Iic 0)) (x₀,0))
    (hαc : α (x₀,0) ∈ (extChartAt I c).source)
    (hαd : α (x₀,0) ∈ (extChartAt I d).source)
    (hβc : β (x₀,0) ∈ (extChartAt I c).source)
    (hβd : β (x₀,0) ∈ (extChartAt I d).source) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ×ˢ Ioo (-r) r ⊆ W ∧
      ∀ p ∈ ball x₀ r ×ˢ Ioc (-r) 0,
        (α p ∈ (extChartAt I c).source ∩ (extChartAt I d).source) ∧
        (β p ∈ (extChartAt I c).source ∩ (extChartAt I d).source) ∧
        extChartAt I c (α p) ∈ BoundaryChartTransitionJet.domain I d c ∧
        extChartAt I c (β p) ∈ BoundaryChartTransitionJet.domain I d c := by
  have ho : IsOpen ((extChartAt I c).source ∩ (extChartAt I d).source) := by
    simp only [extChartAt_source]
    exact (chartAt H c).open_source.inter (chartAt H d).open_source
  obtain ⟨r, hr, hw, hf⟩ := exists_old_side_rectangle hW h0
    (hα.prodMk hβ) (ho.prod ho) ⟨⟨hαc,hαd⟩,hβc,hβd⟩
  refine ⟨r, hr, hw, ?_⟩
  intro p hp
  obtain ⟨ha, hb⟩ := hf hp
  exact ⟨ha, hb, chart_mem_domain I c d (α p) ha.1 ha.2,
    chart_mem_domain I c d (β p) hb.1 hb.2⟩

/-- A coordinate family already retained in its own chart automatically
stays in the transition domain of any second chart containing its base point. -/
theorem exists_coordinate_overlap {P : Type*} [PseudoMetricSpace P]
    (c d : M) {γ : P × ℝ → E} {W : Set (P × ℝ)} {x₀ : P}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hγ : ContinuousWithinAt γ (W ∩ (univ ×ˢ Iic 0)) (x₀,0))
    (hret : MapsTo γ (W ∩ (univ ×ˢ Iic 0)) (extChartAt I c).target)
    (hd : (extChartAt I c).symm (γ (x₀,0)) ∈ (extChartAt I d).source) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ×ˢ Ioo (-r) r ⊆ W ∧
      MapsTo γ (ball x₀ r ×ˢ Ioc (-r) 0) (BoundaryChartTransitionJet.domain I d c) := by
  have hbase : (x₀,(0 : ℝ)) ∈ W ∩ (univ ×ˢ Iic 0) :=
    ⟨h0, mem_univ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hf := (continuousAt_extChartAt_symm'' (hret hbase)).comp_continuousWithinAt hγ
  have ho : IsOpen (extChartAt I d).source := by
    rw [extChartAt_source]
    exact (chartAt H d).open_source
  obtain ⟨r, hr, hw, hm⟩ := exists_old_side_rectangle hW h0 hf ho hd
  refine ⟨r, hr, hw, ?_⟩
  intro p hp
  have hpW := hw (show p ∈ ball x₀ r ×ˢ Ioo (-r) r from
    ⟨hp.1, hp.2.1, lt_of_le_of_lt hp.2.2 hr⟩)
  change γ p ∈ (extChartAt I c).target ∧ (extChartAt I c).symm (γ p) ∈ (extChartAt I d).source
  exact ⟨hret ⟨hpW, mem_univ _, hp.2.2⟩, hm hp⟩

end SteklovLean.BoundaryFamilyOverlap

/-- info: 'SteklovLean.BoundaryFamilyOverlap.exists_old_side_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFamilyOverlap.exists_old_side_rectangle

/-- info: 'SteklovLean.BoundaryFamilyOverlap.chart_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFamilyOverlap.chart_mem_domain

/-- info: 'SteklovLean.BoundaryFamilyOverlap.exists_common_chart_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFamilyOverlap.exists_common_chart_overlap

/-- info: 'SteklovLean.BoundaryFamilyOverlap.exists_coordinate_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFamilyOverlap.exists_coordinate_overlap
