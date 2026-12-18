module

public import SteklovLean.ChartOverlap

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.LocalC1ScalarExtension

/-- Local C1 regularity near a compact set supplies a global C1 representative
with the same germ at every point of that compact set. -/
theorem exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ p ∈ K, g =ᶠ[𝓝 p] f := by
  obtain ⟨χ, hχ, hχc, hχU, hχone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open hK hU hKU
  let g : E → ℝ := fun x ↦ f x * χ x
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ U
    · exact (hf.contDiffAt (hU.mem_nhds hp)).mul (hχ.of_le (by simp)).contDiffAt
    · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : E ↦ (0 : ℝ))
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        (show p ∉ tsupport χ from fun h ↦ hp (hχU h))] with x hx
      simp only [g, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  refine ⟨g, hg, ?_, ?_⟩
  · exact hχc.mono (support_mul_subset_right f χ)
  · intro p hp
    filter_upwards [eventually_nhdsSet_iff_forall.mp hχone p hp] with x hx
    simp only [g, hx, mul_one]

end SteklovLean.LocalC1ScalarExtension

/-- info: 'SteklovLean.LocalC1ScalarExtension.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalC1ScalarExtension.exists_extension
