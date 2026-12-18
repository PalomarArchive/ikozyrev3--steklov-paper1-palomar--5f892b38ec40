module

public import SteklovLean.PlaneWeakDifferenceLimit

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace SteklovLean.PlaneFluxTestIntegral

/-- Compact-local L2 flux gives integrability of each actual derivative pairing,
so the finite sum in the divergence equation may be moved through the integral. -/
theorem components (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (A : Fin 2 → ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ)
    (hA : ∀ i, MemLp (A i) 2 (volume.restrict (tsupport φ))) :
    (∀ i, Integrable (fun x ↦ fderiv ℝ φ x (w i) * A i x) volume) ∧
    (∫ x, ∑ i : Fin 2, fderiv ℝ φ x (w i) * A i x) =
      ∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * A i x := by
  have hi (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ φ x (w i) * A i x) volume := by
    have hd : Continuous (fun x ↦ fderiv ℝ φ x (w i)) :=
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hm : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 (volume.restrict (tsupport φ)) :=
      (memLp_two_iff_integrable_sq_norm (hd.continuousOn.aestronglyMeasurable
        (isClosed_tsupport φ).measurableSet)).mpr
        ((hd.norm.pow 2).continuousOn.integrableOn_compact hc)
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
      (hm.integrable_mul (hA i))
    intro x hx
    by_contra hn
    have hz : fderiv ℝ φ x (w i) = 0 := by
      by_contra hne
      exact hn ((tsupport_fderiv_apply_subset ℝ (w i)) (subset_tsupport _ hne))
    exact hx (by simp [hz])
  exact ⟨hi, integral_finset_sum _ (fun i _ ↦ hi i)⟩

end SteklovLean.PlaneFluxTestIntegral

/-- info: 'SteklovLean.PlaneFluxTestIntegral.components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneFluxTestIntegral.components
