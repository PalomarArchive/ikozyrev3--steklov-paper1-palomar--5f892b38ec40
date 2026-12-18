module
public import SteklovLean.WeakLineCompactChain
public import SteklovLean.ChartOverlap
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SteklovLean.WeakLineUnweight
open WeakDeriv

theorem exists_smooth_local_inverse {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {x : ℝ} (hx : w x ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (fun y ↦ ψ y * w y) =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  let U : Set ℝ := {y | w y ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage hw.continuous
  obtain ⟨χ,hχ,_,hχU,hχnear,_⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open (isCompact_singleton : IsCompact ({x} : Set ℝ))
      hU (singleton_subset_iff.mpr hx)
  let ψ : ℝ → ℝ := fun y ↦ χ y * (w y)⁻¹
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.mul (hw.contDiffAt.inv hy)
    · have hnot : y ∉ tsupport χ := fun H ↦ hy (hχU H)
      have he : ψ =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
        simp only [ψ,image_eq_zero_of_notMem_tsupport hz,zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  refine ⟨ψ,hψ,?_⟩
  have hn : ∀ᶠ y in 𝓝 x, χ y = 1 := by simpa only [nhdsSet_singleton] using hχnear
  filter_upwards [hn,hU.mem_nhds hx] with y hy hw'
  change w y ≠ 0 at hw'
  simp [ψ,hy,hw']

theorem exists_unweighted_local {w f g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hw : ContDiff ℝ ∞ w)
    (H : HasWeakLineDerivAtOnLocallyL2 volume (fun y ↦ w y * f y) g 1 U)
    {x : ℝ} (hx : x ∈ U) (hxw : w x ≠ 0) :
    ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ h : ℝ → ℝ, HasWeakLineDerivAtOnLocallyL2 volume f h 1 W := by
  obtain ⟨ψ,hψ,he⟩ := exists_smooth_local_inverse hw hxw
  obtain ⟨W,hW,hWo,hxW⟩ := mem_nhds_iff.mp (Filter.Eventually.and he (hU.mem_nhds hx))
  refine ⟨W,hWo,hxW,fun y hy ↦ (hW hy).2,_,
    ((H.mul_smooth_locallyL2 hψ).restrict (fun y hy ↦ (hW hy).2)).congr_on ?_ (fun _ _ ↦ rfl)⟩
  intro y hy
  have heq : ψ y * w y = 1 := (hW hy).1
  rw [← mul_assoc,heq,one_mul]
end SteklovLean.WeakLineUnweight
