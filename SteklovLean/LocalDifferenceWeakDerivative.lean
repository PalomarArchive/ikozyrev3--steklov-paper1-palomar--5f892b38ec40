module

public import SteklovLean.PlaneDifferenceWeakSubsequence
public import SteklovLean.PlaneWeakDifferenceIdentification
public import SteklovLean.WeakDeriv

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace SteklovLean.LocalDifferenceWeakDerivative
open PlaneDifferenceIntegration

/-- A uniform local squared-difference bound constructs a genuine weak
L2 directional derivative of the original local reading. The outer indicator
is built and removed inside the proof; no global integrability hypothesis,
weak limit or derivative identity is imposed on the original function. -/
theorem exists_derivative {V C : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hC : IsCompact C)
    (hVC : V ⊆ C) (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict C))
    (v : ℝ × ℝ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hshift : ∀ h : ℝ, 0 < h → ‖h•v‖ < δ → ∀ x ∈ V, x+h•v ∈ C)
    (hb : ∀ h : ℝ, 0 < h → ‖h•v‖ < δ → (∫ x in V, (quotient f v h x)^2) ≤ B) :
    ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict V) ∧ (∫ x in V, (g x)^2) ≤ B ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume f g v V := by
  obtain ⟨s, hs, ht, g, hg, hgB, hw⟩ := PlaneDifferenceWeakSubsequence.exists_limit
    hV hC.measurableSet hVC f hf v δ B hδ hB hshift hb
  let F := C.indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr hf
  have hF1 : Integrable F volume := by
    let : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
    exact (integrable_indicator_iff hC.measurableSet).mpr (hf.integrable (by norm_num))
  have hq (n : ℕ) : EqOn (quotient F v (s n)) (quotient f v (s n)) V := by
    intro x hx
    simp only [quotient, F, indicator_of_mem (hVC hx),
      indicator_of_mem (hshift (s n) (hs n).1 (hs n).2 x hx)]
  have hwF (φ : ℝ × ℝ → ℝ) (hφ : MemLp φ 2 (volume.restrict V)) :
      Tendsto (fun n ↦ ∫ x in V, quotient F v (s n) x*φ x) atTop (𝓝 (∫ x in V, g x*φ x)) := by
    have he (n : ℕ) : (∫ x in V, quotient F v (s n) x*φ x) =
        ∫ x in V, quotient f v (s n) x*φ x := by
      apply setIntegral_congr_fun hV
      intro x hx
      dsimp only
      rw [hq n hx]
    simp_rw [he]
    exact hw φ hφ
  refine ⟨g, hg, hgB, ?_, ?_⟩
  · intro φ hφ hc hsupp
    obtain ⟨_, _, he⟩ := PlaneWeakDifferenceIdentification.equation V F g hF hF1 hg v s
      (fun n ↦ ne_of_gt (hs n).1) ht hwF φ (hφ.of_le (by norm_num)) hc hsupp
    have hfi : (∫ x in V, F x*fderiv ℝ φ x v) = ∫ x in V, f x*fderiv ℝ φ x v := by
      apply setIntegral_congr_fun hV
      intro x hx
      dsimp only
      rw [show F x = f x from indicator_of_mem (hVC hx) f]
    rw [hfi] at he
    have hleft : (∫ x in V, f x*fderiv ℝ φ x v) = ∫ x, f x*fderiv ℝ φ x v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hd : fderiv ℝ φ x v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y ↦ fderiv ℝ φ y v) (fun hy ↦ hx (hsupp ((tsupport_fderiv_apply_subset ℝ v) hy)))
      rw [hd, mul_zero]
    have hright : (∫ x in V, g x*φ x) = ∫ x, g x*φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsupp hy)), mul_zero])
    rw [hleft, hright] at he
    linarith
  · intro K _ hKV
    exact ⟨hf.mono_measure (Measure.restrict_mono (hKV.trans hVC) le_rfl),
      hg.mono_measure (Measure.restrict_mono hKV le_rfl)⟩

end SteklovLean.LocalDifferenceWeakDerivative

/-- info: 'SteklovLean.LocalDifferenceWeakDerivative.exists_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalDifferenceWeakDerivative.exists_derivative
