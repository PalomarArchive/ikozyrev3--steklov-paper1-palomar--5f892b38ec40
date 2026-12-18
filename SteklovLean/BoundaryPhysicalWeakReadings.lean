module
public import SteklovLean.BoundaryMeasurePhysicalH1
public import SteklovLean.BoundaryWeakPeriodization
public import SteklovLean.CompactWeakLineGluing

@[expose] public section

/-! Reconstruction of physical H¹ from literal local weak readings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ENNReal ContDiff Topology BigOperators

namespace SteklovLean.BoundaryMeasureSobolevSpace.Localization
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryLocalizationSystem
open BoundaryLinePeriodization BoundaryRealL2
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M} {r : ℕ}
  {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale)

theorem mem_range_one_of_weak_readings (u : Lp ℝ 2 ν) (q : M → ℝ)
    (hq : (u : M → ℝ) =ᵐ[ν] q)
    (hl : ∀ i,∃ v : ℝ → ℝ,
      MemLp (fun y ↦ weight e C P Q i y*q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) y)) 2 volume ∧
      MemLp v 2 volume ∧
      WeakDeriv.HasWeakLineDerivAt volume
        (fun y ↦ weight e C P Q i y*q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) y)) v 1 ∧
      tsupport v ⊆ tsupport (weight e C P Q i)) :
    u ∈ range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  rw [A.mem_range_physical_one_iff_weak]
  intro i
  obtain ⟨v,hf,hv,hweak,hvs⟩ := hl i
  let f : ℝ → ℝ := fun y ↦ weight e C P Q i y*q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) y)
  let G := scale • periodize A.positive_scale (hv.toLp v)
  have hG : (G : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ scale*v (parameter scale θ) := by
    filter_upwards [Lp.coeFn_smul scale (periodize A.positive_scale (hv.toLp v)),
      periodize_coe_ae A.positive_scale _ hv.coeFn_toLp] with θ hθ hvθ
    exact hθ.trans (congrArg (fun x : ℝ ↦ scale*x) hvθ)
  have hfs : tsupport f ⊆ tsupport (weight e C P Q i) := tsupport_mul_subset_left
  have hwindow : tsupport (weight e C P Q i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro y hy
    have H := abs_lt.mp (A.support_margin i y (support_weight e C P Q i hy))
    have hp := mul_pos A.positive_scale Real.pi_pos
    constructor <;> nlinarith [H.1,H.2]
  refine ⟨G,BoundaryWeakPeriodization.weakAngular_of_weakLine hf hv hweak
    ((compact_weight e C P Q i).of_isClosed_subset (isClosed_tsupport f) hfs)
    ((compact_weight e C P Q i).of_isClosed_subset (isClosed_tsupport v) hvs)
    A.positive_scale
    (fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := f) (fun h ↦ hy (hwindow (hfs h))))
    (fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := v) (fun h ↦ hy (hwindow (hvs h))))
    (A.reading i u q hq) hG⟩
theorem mem_range_one_of_local_weak_readings (u : Lp ℝ 2 ν) (q : M → ℝ)
    (hq : (u : M → ℝ) =ᵐ[ν] q)
    (hl : ∀ i, ∀ x ∈ tsupport (weight e C P Q i),
      ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ ∃ g : ℝ → ℝ,
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (fun y ↦ q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) y)) g 1 W) :
    u ∈ range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  apply A.mem_range_one_of_weak_readings u q hq
  intro i
  exact CompactWeakLineGluing.exists_cutoff_weak
    (smooth_weight e C P Q i) (compact_weight e C P Q i) (hl i)
end SteklovLean.BoundaryMeasureSobolevSpace.Localization

