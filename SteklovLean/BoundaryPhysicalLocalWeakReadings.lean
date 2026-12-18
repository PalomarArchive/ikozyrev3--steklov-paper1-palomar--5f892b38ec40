module
public import SteklovLean.BoundaryMeasurePhysicalH1
public import SteklovLean.BoundaryWeakPeriodization
public import SteklovLean.CompactWeakLineGluing
public import SteklovLean.WeakLineUnweight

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

theorem exists_local_weak_reading
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (q : M → ℝ)
    (hq : (A.physical (by norm_num) u : M → ℝ) =ᵐ[ν] q)
    (i : Fin r) {x : ℝ} (hx : weight e C P Q i x ≠ 0) :
    ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧
      ∃ g : ℝ → ℝ, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun y ↦ q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) y)) g 1 W := by
  let J : Set ℝ := Ioo (-scale * Real.pi) (scale * Real.pi)
  have hJ : x ∈ J := by
    have hm := abs_lt.mp (A.support_margin i x (support_weight e C P Q i (subset_tsupport _ hx)))
    have hp := mul_pos A.positive_scale Real.pi_pos
    constructor <;> linarith [hm.1,hm.2]
  have hr := QuasiMeasurePreserving.ae_eq_comp
    (BoundaryInverseParameter.angleParameter_quasiMeasurePreserving A.positive_scale
      (K := J) Ioo_subset_Icc_self) (A.reading i _ q hq)
  have he : (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (BoundaryInverseParameter.angleParameter scale t)) =ᵐ[volume.restrict J]
      (fun t ↦ weight e C P Q i t *
        q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)) := by
    filter_upwards [hr,ae_restrict_mem measurableSet_Ioo] with t ht htJ
    simpa only [comp_apply,BoundaryInverseParameter.parameter_angleParameter A.positive_scale (Ioo_subset_Ioc_self htJ)] using ht
  have H := (A.localDerivativeOne_weakLine u i).congr_ae_on
    ((ae_restrict_iff' measurableSet_Ioo).mp he) (.of_forall (fun _ _ ↦ rfl))
  obtain ⟨W,hW,hxW,_,g,hg⟩ := WeakLineUnweight.exists_unweighted_local isOpen_Ioo
    (smooth_weight e C P Q i) H hJ hx
  exact ⟨W,hW,hxW,g,hg⟩
end SteklovLean.BoundaryMeasureSobolevSpace.Localization
