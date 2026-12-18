module

public import SteklovLean.ConformalPuncturedMetricPatching

@[expose] public section

/-!
# Simultaneous cutoff packets for finitely many conformal ends

The global metric assembly needs more than an abstract cutoff: its support
must stay inside a strictly smaller disk so the local metric equals the old
metric before reaching the outer seam of the end chart.  This file constructs
such a packet independently for every end and retains the full-disk
smoothness and positivity for the patched coefficient. The multiplier
is required only on the punctured disk where the old metric is defined.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Metric Set Topology
open scoped ContDiff

namespace SteklovLean.FinitePunctureCutoffFamily

open ConformalMetricPatching

/-- All scalar data needed to patch one conformal end. -/
structure EndPatchData (μ : ℂ → ℝ) (R r ρ : ℝ) where
  inner_radius_nonneg : 0 ≤ r
  inner_radius_lt : r < ρ
  support_radius_lt : ρ < R
  χ : ℂ → ℝ
  contDiff_χ : ContDiff ℝ ∞ χ
  compactSupport_χ : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ ball (0 : ℂ) ρ
  one_near_inner : ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) r), χ z = 1
  cutoff_zero : χ 0 = 1
  zero_mem_tsupport : (0 : ℂ) ∈ tsupport χ
  range_χ : ∀ z, χ z ∈ Icc (0 : ℝ) 1
  patched_eq_one_near_inner :
    patchedCoefficient χ μ =ᶠ[𝓝ˢ (closedBall (0 : ℂ) r)] 1
  patched_eq_original_outside :
    EqOn (patchedCoefficient χ μ) μ (tsupport χ)ᶜ
  contDiffOn_patched : ContDiffOn ℝ ∞
    (patchedCoefficient χ μ) (ball (0 : ℂ) R)
  patched_pos : ∀ z ∈ ball (0 : ℂ) R, 0 < patchedCoefficient χ μ z
  contDiffOn_multiplier : ContDiffOn ℝ ∞
    (conformalMultiplier χ μ) (ball (0 : ℂ) R \ {0})
  multiplier_pos : ∀ z ∈ ball (0 : ℂ) R \ {0}, 0 < conformalMultiplier χ μ z

/-- Positivity of the original conformal coefficient is recoverable from
the two positive coefficients already stored in `EndPatchData`. -/
theorem EndPatchData.mu_pos
    {μ : ℂ → ℝ} {R r ρ : ℝ} (data : EndPatchData μ R r ρ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R \ {0}) : 0 < μ z := by
  have hquot := data.multiplier_pos z hz
  rw [conformalMultiplier] at hquot
  rcases (div_pos_iff.mp hquot) with h | h
  · exact h.2
  · exfalso
    linarith [data.patched_pos z hz.1]

/-- A single end admits a cutoff supported in `D_ρ`, equal to one near the
closed inner disk `D̄_r`. The patched metric extends across zero; the old
coefficient and the multiplier are required only on the punctured disk. -/
theorem exists_endPatchData
    (μ : ℂ → ℝ) {R r ρ : ℝ}
    (hr0 : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hμ : ContDiffOn ℝ ∞ μ (ball (0 : ℂ) R \ {0}))
    (hμpos : ∀ z ∈ ball (0 : ℂ) R \ {0}, 0 < μ z) :
    Nonempty (EndPatchData μ R r ρ) := by
  have hK : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
  have hU : IsOpen (ball (0 : ℂ) ρ) := isOpen_ball
  have hKU : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) ρ := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    exact hz.trans_lt hrρ
  rcases exists_contDiff_cutoff_one_on_compact_subset_open_Icc hK hU hKU with
    ⟨χ, hχ, hχcompact, hχsupport, hχone, hχrange⟩
  have hχoneZero : χ =ᶠ[𝓝 (0 : ℂ)] 1 :=
    Filter.Eventually.filter_mono (nhds_le_nhdsSet (by
      simpa [mem_closedBall] using hr0)) hχone
  have hpatchedSmooth : ContDiffOn ℝ ∞
      (patchedCoefficient χ μ) (ball (0 : ℂ) R) :=
    contDiffOn_patchedCoefficient_of_punctured isOpen_ball hχ.contDiffOn hμ hχoneZero
  have hpatchedPos : ∀ z ∈ ball (0 : ℂ) R,
      0 < patchedCoefficient χ μ z := by
    intro z hz
    exact patchedCoefficient_pos_of_punctured (fun x _ ↦ hχrange x) hμpos
      hχoneZero.eq_of_nhds hz
  have hmultSmooth : ContDiffOn ℝ ∞
      (conformalMultiplier χ μ) (ball (0 : ℂ) R \ {0}) :=
    contDiffOn_conformalMultiplier_of_punctured hχ.contDiffOn hμ hμpos
  have hmultPos : ∀ z ∈ ball (0 : ℂ) R \ {0},
      0 < conformalMultiplier χ μ z := by
    intro z hz
    exact conformalMultiplier_pos
      (hχrange z).1 (hχrange z).2 (hμpos z hz)
  refine ⟨{
    inner_radius_nonneg := hr0
    inner_radius_lt := hrρ
    support_radius_lt := hρR
    χ := χ
    contDiff_χ := hχ
    compactSupport_χ := hχcompact
    tsupport_subset := hχsupport
    one_near_inner := hχone
    cutoff_zero := hχone.self_of_nhdsSet 0 (by simpa [mem_closedBall] using hr0)
    zero_mem_tsupport := subset_tsupport χ (by
      change χ 0 ≠ 0
      rw [hχone.self_of_nhdsSet 0 (by simpa [mem_closedBall] using hr0)]
      norm_num)
    range_χ := hχrange
    patched_eq_one_near_inner := eventuallyEq_patchedCoefficient_one hχone
    patched_eq_original_outside := ?_
    contDiffOn_patched := hpatchedSmooth
    patched_pos := hpatchedPos
    contDiffOn_multiplier := hmultSmooth
    multiplier_pos := hmultPos }⟩
  intro z hz
  exact patchedCoefficient_eq_original_of_eq_zero
    (image_eq_zero_of_notMem_tsupport hz)

/-- Simultaneous choice of compatible scalar patch packets for every end. -/
theorem exists_endPatchData_family
    {J : Type*} (μ : J → ℂ → ℝ) (R r ρ : J → ℝ)
    (hr0 : ∀ l, 0 ≤ r l)
    (hrρ : ∀ l, r l < ρ l) (hρR : ∀ l, ρ l < R l)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z) :
    Nonempty (∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) := by
  exact ⟨fun l ↦ Classical.choice <|
    exists_endPatchData (μ l) (hr0 l) (hrρ l) (hρR l) (hμ l) (hμpos l)⟩

end SteklovLean.FinitePunctureCutoffFamily

section AxiomCheck

open SteklovLean.FinitePunctureCutoffFamily

/-- info: 'SteklovLean.FinitePunctureCutoffFamily.exists_endPatchData_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_endPatchData_family

end AxiomCheck
