module

public import SteklovLean.PlaneEnergyDifferenceTest
public import SteklovLean.PlaneFlatBuffer

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.PlaneRawEnergyFlux
open PlaneDifferenceIntegration

/-- The original weak equation implies the energy identity with the outer
difference transferred to the raw flux, after exact removal of the constructed cutoff. Each transferred pairing
is integrable; no derivative or difference of the source is required. -/
theorem equation {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (A : Fin 2 → ℝ × ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ)
    (hA : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → ∀ i, MemLp (A i) 2 (volume.restrict C))
    (hρ : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → MemLp ρ 2 (volume.restrict C))
    (H : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * A i x) = ∫ x, φ x * ρ x)
    {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n))
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i) - G i x)
      2 volume).toReal) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : Set (ℝ × ℝ),
      IsCompact B ∧ tsupport ψ ⊆ B ∧ B ⊆ U ∧
      (∀ x ∈ tsupport ψ, ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ → x + h • v ∈ B) ∧
      ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
        let W := fun x ↦ ψ x * quotient f v h x
        let J := fun i x ↦ ψ x * quotient (G i) v h x + fderiv ℝ ψ x (w i) * quotient f v h x
        (∀ i, Integrable (fun x ↦ J i x * quotient (A i) v h x) volume) ∧
        Integrable (fun x ↦ quotient W v (-h) x * ρ x) volume ∧
        (∑ i : Fin 2, ∫ x, J i x * quotient (A i) v h x) =
          -(∫ x, quotient W v (-h) x * ρ x) := by
  obtain ⟨δ, hδ, B, C, χ, hB, hKB, hBC, hC, hCU, hχ, hχc, hχC, hone, hshift, hb⟩ :=
    PlaneFlatBuffer.exists_buffer hc hU hs
  have hAL i : MemLp (C.indicator (fun x ↦ χ x * A i x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hA C hC hCU i)
        hC hχ.continuous.continuousOn)
  have hRL : MemLp (C.indicator (fun x ↦ χ x * ρ x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hρ C hC hCU)
        hC hχ.continuous.continuousOn)
  refine ⟨δ, hδ, B, hB, hKB, hBC.trans hCU, hshift, ?_⟩
  intro v h hh W J
  obtain ⟨hV, hW, hVL, ht, hJ⟩ :=
    PlaneCutoffApproximation.difference ψ hψ hc hu w huL hf hv hD hG hd v h
  have hh' : ‖(-h) • v‖ < δ := by simpa only [neg_smul, norm_neg] using hh
  have he : (∑ i : Fin 2, ∫ x, quotient (J i) v (-h) x *
      C.indicator (fun y ↦ χ y * A i y) x) =
      ∫ x, quotient W v (-h) x * C.indicator (fun y ↦ χ y * ρ y) x := by
    apply PlaneDifferenceDerivative.pass_equation
      (fun n ↦ (hV n).1.differentiable (by norm_num)) hVL hW ht w
      (fun n i ↦ (hJ i).2.1 n) (fun i ↦ (hJ i).1) (fun i ↦ (hJ i).2.2) hAL hRL v (-h)
    intro n
    have hsub := hb _ (hV n).2.2 v (-h) hh'
    exact PlaneDifferenceCommonSupport.equation _ χ ρ A w (hsub.trans hBC)
      (fun x hx ↦ (hone x (hsub hx)).self_of_nhds)
      (H _ (PlaneDifferenceTest.regular (hV n).1 v (-h))
        (PlaneDifferenceTest.compact (hV n).2.1 v (-h)) (hsub.trans (hBC.trans hCU)))
  have hpair (i : Fin 2) : (fun x ↦ J i x * quotient (C.indicator (fun y ↦ χ y * A i y)) v h x) =
      (fun x ↦ J i x * quotient (A i) v h x) := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [PlaneFlatBuffer.difference hBC hone (A i) x v h (hKB hx) (hshift x hx v h hh)]
    · have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hdψ : fderiv ℝ ψ x (w i) = 0 := by
        by_contra hn
        exact hx ((tsupport_fderiv_apply_subset ℝ (w i)) (subset_tsupport _ hn))
      simp [J, hzero, hdψ]
  have hWs : tsupport W ⊆ tsupport ψ := tsupport_mul_subset_left
  have hWsub := hb W hWs v (-h) hh'
  have hr : (fun x ↦ quotient W v (-h) x * C.indicator (fun y ↦ χ y * ρ y) x) =
      (fun x ↦ quotient W v (-h) x * ρ x) := by
    funext x
    exact PlaneDifferenceCommonSupport.scalar_pair _ ρ χ (hWsub.trans hBC)
      (fun x hx ↦ (hone x (hWsub hx)).self_of_nhds) x
  have hibp i := PlaneDifferenceIntegration.integration_by_parts (hJ i).1 (hAL i) v (-h)
  simp only [neg_neg] at hibp
  have hraw i : Integrable (fun x ↦ J i x * quotient (A i) v h x) volume := by
    rw [← hpair i]
    exact (hibp i).2.1
  have hsource : Integrable (fun x ↦ quotient W v (-h) x * ρ x) volume := by
    rw [← hr]
    exact (PlaneDifferenceIntegration.memLp hW v (-h)).integrable_mul hRL
  refine ⟨hraw, hsource, ?_⟩
  have hi (i : Fin 2) : (∫ x, quotient (J i) v (-h) x * C.indicator (fun y ↦ χ y * A i y) x) =
      -(∫ x, J i x * quotient (A i) v h x) := by
    rw [← hpair i]
    exact (hibp i).2.2
  simp_rw [hi] at he
  rw [Finset.sum_neg_distrib, hr] at he
  linarith

end SteklovLean.PlaneRawEnergyFlux

/-- info: 'SteklovLean.PlaneRawEnergyFlux.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneRawEnergyFlux.equation
