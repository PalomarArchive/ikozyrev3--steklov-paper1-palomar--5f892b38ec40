module

public import SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-! # Bounded coefficients constant off a compact half-plane set
Only one-sided C¹ regularity is needed; no extension regularity across
the boundary or compact support of the coefficient itself is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace SteklovLean.HalfSpaceConstantOutsideCompact
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
local notation "μ" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {K : Set CoordinatePlane} {c : ℝ}

theorem memLp_top (hK : IsCompact K) (hf : ContinuousOn f upperHalfPlane)
    (he : ∀ x ∈ upperHalfPlane, x ∉ K → f x = c) : MemLp f ⊤ μ := by
  obtain ⟨B, hB⟩ := (hK.inter_right isClosed_upper).exists_bound_of_continuousOn
    (hf.mono inter_subset_right)
  apply memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_upperHalfPlane) (max B ‖c‖)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  by_cases hxK : x ∈ K
  · exact (hB x ⟨hxK, hx⟩).trans (le_max_left _ _)
  · rw [he x hx hxK]
    exact le_max_right _ _

/-- All within derivatives are bounded on the physical half-plane.
Their possible behavior outside the half-plane is irrelevant. -/
theorem withinPartial_memLp_top (hK : IsCompact K)
    (hf : ContDiffOn ℝ 1 f upperHalfPlane)
    (he : ∀ x ∈ upperHalfPlane, x ∉ K → f x = c) (i : Fin 2) :
    MemLp (withinPartial f i) ⊤ μ := by
  have hd := continuousOn_withinPartial hf i
  obtain ⟨B, hB⟩ := (hK.inter_right isClosed_upper).exists_bound_of_continuousOn
    (hd.mono inter_subset_right)
  apply memLp_top_of_bound (hd.aestronglyMeasurable measurableSet_upperHalfPlane) (max B 0)
  have hu : ∀ᵐ x ∂μ, x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [hu] with x hx
  change 0 < x 0 at hx
  have hxU : x ∈ upperHalfPlane := show 0 ≤ x 0 from hx.le
  by_cases hxK : x ∈ K
  · exact (hB x ⟨hxK, hxU⟩).trans (le_max_left _ _)
  · have hn : f =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [upper_mem_nhds hx, hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy hn
      exact he y hy hn
    have hz : withinPartial f i x = 0 := by
      simp [withinPartial, hn.fderivWithin_eq_of_nhds,
        fderivWithin_of_mem_nhds (upper_mem_nhds hx)]
    rw [hz, norm_zero]
    exact le_max_right _ _

end SteklovLean.HalfSpaceConstantOutsideCompact

/-- info: 'SteklovLean.HalfSpaceConstantOutsideCompact.withinPartial_memLp_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceConstantOutsideCompact.withinPartial_memLp_top
