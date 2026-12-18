module

public import SteklovLean.ConformalBoundaryReparameterization
public import SteklovLean.ConformalCrossChartContinuity
public import SteklovLean.BoundaryFamilyOverlap

@[expose] public section

/-! Target old-rectangle retention follows from physical side geometry and continuity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalCrossChartRetention
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
open ConformalReflectedInitialNormal BoundaryChartTransitionJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e




open ConformalReflectedLinearInverse ConformalCrossChartPhase

open FullChartBoundaryParameter FullChartBoundaryTransition ConformalPhysicalNeighborhood
open ConformalSmoothBoundaryInitialData

open Metric ConformalBoundaryReparameterization

/-- The original chart transition preserves membership in the physical old side. -/
theorem position_mem_left (c d : M) (z zd : E) (hzd : zd ∈ frontier (range I))
    {x : Plane} (hx : reflectedPoint b z x ∈ BoundaryChartTransitionJet.domain I d c) :
    position I b c d z zd x ∈ ProductHalfPlaneC1Splice.left := by
  have hy : BoundaryChartTransitionJet.transition I d c (reflectedPoint b z x) ∈
      (extChartAt I d).target := (extChartAt I d).map_source hx.2
  unfold position
  rw [inversePoint_eq_coordinates e]
  exact reflectedCoordinates_mem_left e zd hzd (extChartAt_target_subset_range d hy)

/-- At the target coordinate center the composite position is exactly zero. -/
theorem position_at_center (c d : M) (z : E) (x : Plane) :
    position I b c d z (BoundaryChartTransitionJet.transition I d c (reflectedPoint b z x)) x = 0 := by
  simp [position, inversePoint]

/-- One radius retains the transformed family in any prescribed target old
half-rectangle. No target rectangle-retention hypothesis is supplied. -/
theorem exists_target_old_rectangle {P : Type*} [PseudoMetricSpace P]
    (c d : M) (z zd : E) (hzd : zd ∈ frontier (range I))
    {γ : P × ℝ → Plane} {W : Set (P × ℝ)} {x₀ : P}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hγ : ContinuousOn γ (W ∩ (univ ×ˢ Iic 0)))
    (hmap : MapsTo (fun p => reflectedPoint b z (γ p)) (W ∩ (univ ×ˢ Iic 0))
      (BoundaryChartTransitionJet.domain I d c))
    (hcentre : zd = BoundaryChartTransitionJet.transition I d c (reflectedPoint b z (γ (x₀,0))))
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ×ˢ Ioo (-r) r ⊆ W ∧
      MapsTo (fun p => position I b c d z zd (γ p))
        (ball x₀ r ×ˢ Ioc (-r) 0) (Ioc (-R) 0 ×ˢ Ioo (-R) R) := by
  have hbase : (x₀,(0 : ℝ)) ∈ W ∩ (univ ×ˢ Iic 0) :=
    ⟨h0, mem_univ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hp := (ConformalCrossChartContinuity.phase_continuousOn I b c d z zd
    hγ (continuousOn_const (c := (0 : Plane))) hmap).fst
  have hz : position I b c d z zd (γ (x₀,0)) = 0 := by
    rw [hcentre]
    exact position_at_center e c d z _
  have ho : IsOpen (Ioo (-R) R ×ˢ Ioo (-R) R) := isOpen_Ioo.prod isOpen_Ioo
  have hb : position I b c d z zd (γ (x₀,0)) ∈ Ioo (-R) R ×ˢ Ioo (-R) R := by
    rw [hz]
    exact ⟨⟨by simpa using neg_neg_of_pos hR, hR⟩, ⟨by simpa using neg_neg_of_pos hR, hR⟩⟩
  obtain ⟨r, hr, hw, hm⟩ := BoundaryFamilyOverlap.exists_old_side_rectangle hW h0
    (hp _ hbase) ho hb
  refine ⟨r, hr, hw, ?_⟩
  intro p hp'
  have hpW := hw (show p ∈ ball x₀ r ×ˢ Ioo (-r) r from
    ⟨hp'.1, hp'.2.1, lt_of_le_of_lt hp'.2.2 hr⟩)
  have hs := position_mem_left e c d z zd hzd (hmap ⟨hpW, mem_univ _, hp'.2.2⟩)
  exact ⟨⟨(hm hp').1.1, hs.1⟩, (hm hp').2⟩

/-- Retention around any interior angular parameter of the target old rectangle,
without requiring the target chart center to equal the base point. -/
theorem exists_target_old_rectangle_at {P : Type*} [PseudoMetricSpace P]
    (c d : M) (z zd : E) (hzd : zd ∈ frontier (range I))
    {γ : P × ℝ → Plane} {W : Set (P × ℝ)} {x₀ : P}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hγ : ContinuousOn γ (W ∩ (univ ×ˢ Iic 0)))
    (hmap : MapsTo (fun p => reflectedPoint b z (γ p)) (W ∩ (univ ×ˢ Iic 0))
      (BoundaryChartTransitionJet.domain I d c))
    {R : ℝ}
    (hb : position I b c d z zd (γ (x₀,0)) ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ×ˢ Ioo (-r) r ⊆ W ∧
      MapsTo (fun p => position I b c d z zd (γ p))
        (ball x₀ r ×ˢ Ioc (-r) 0) (Ioc (-R) 0 ×ˢ Ioo (-R) R) := by
  have hbase : (x₀,(0 : ℝ)) ∈ W ∩ (univ ×ˢ Iic 0) :=
    ⟨h0, mem_univ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hp := (ConformalCrossChartContinuity.phase_continuousOn I b c d z zd
    hγ (continuousOn_const (c := (0 : Plane))) hmap).fst
  have ho : IsOpen (Ioo (-R) R ×ˢ Ioo (-R) R) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨r, hr, hw, hm⟩ := BoundaryFamilyOverlap.exists_old_side_rectangle hW h0
    (hp _ hbase) ho hb
  refine ⟨r, hr, hw, ?_⟩
  intro p hp'
  have hpW := hw (show p ∈ ball x₀ r ×ˢ Ioo (-r) r from
    ⟨hp'.1, hp'.2.1, lt_of_le_of_lt hp'.2.2 hr⟩)
  have hs := position_mem_left e c d z zd hzd (hmap ⟨hpW, mem_univ _, hp'.2.2⟩)
  exact ⟨⟨(hm hp').1.1, hs.1⟩, (hm hp').2⟩

/-- A continuous change of boundary parameter gives a common open time/parameter
rectangle for two independently constructed normal variations (time first). -/
theorem exists_common_time_parameter_rectangle {τ : ℝ → ℝ} {W V : Set (ℝ × ℝ)}
    (hτ : ContinuousAt τ 0) (hτ0 : τ 0 = 0)
    (hW : IsOpen W) (hV : IsOpen V) (h0W : (0,0) ∈ W) (h0V : (0,0) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Ioo (-r) r ×ˢ Ioo (-r) r ⊆ W ∧
      MapsTo (fun p : ℝ × ℝ => (p.1, τ p.2)) (Ioo (-r) r ×ˢ Ioo (-r) r) V := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1, τ p.2)) (0,0) :=
    continuous_fst.continuousAt.prodMk (hτ.comp (f := Prod.snd) continuous_snd.continuousAt)
  have hm : (fun p : ℝ × ℝ => (p.1, τ p.2)) ⁻¹' V ∈ 𝓝 ((0,0) : ℝ × ℝ) := by
    apply hc
    simpa only [hτ0] using hV.mem_nhds h0V
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds h0W) hm)
  have hi : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ ball ((0,0) : ℝ × ℝ) r := by
    intro p hp
    rw [← ball_prod_same]
    simpa only [mem_prod, mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hp
  exact ⟨r, hr, fun p hp => (hb (hi hp)).1, fun p hp => (hb (hi hp)).2⟩

end SteklovLean.ConformalCrossChartRetention

/-- info: 'SteklovLean.ConformalCrossChartRetention.position_mem_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartRetention.position_mem_left

/-- info: 'SteklovLean.ConformalCrossChartRetention.position_at_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartRetention.position_at_center

/-- info: 'SteklovLean.ConformalCrossChartRetention.exists_target_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartRetention.exists_target_old_rectangle

/-- info: 'SteklovLean.ConformalCrossChartRetention.exists_common_time_parameter_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartRetention.exists_common_time_parameter_rectangle

/-- info: 'SteklovLean.ConformalCrossChartRetention.exists_target_old_rectangle_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCrossChartRetention.exists_target_old_rectangle_at
