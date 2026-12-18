module

public import SteklovLean.PlaneCutoffApproximation
public import SteklovLean.PlaneWeakDifferenceLimit

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.PlaneEnergyDifferenceTest
open PlaneDifferenceIntegration

/-- The weak equation admits the solution-dependent test D_{-h}(psi D_h f).
One cutoff and displacement allowance work for all small h and all approximants.
The derivative slots of f need only be L2 limits of actual first derivatives. -/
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
    ∃ δ : ℝ, 0 < δ ∧ ∃ (C : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ),
      IsCompact C ∧ C ⊆ U ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ C ∧
      (∀ i, MemLp (C.indicator (fun x ↦ χ x * A i x)) 2 volume) ∧
      MemLp (C.indicator (fun x ↦ χ x * ρ x)) 2 volume ∧
      ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
        let W := fun x ↦ ψ x * quotient f v h x
        let J := fun i x ↦ ψ x * quotient (G i) v h x + fderiv ℝ ψ x (w i) * quotient f v h x
        (∑ i : Fin 2, ∫ x, quotient (J i) v (-h) x * C.indicator (fun y ↦ χ y * A i y) x) =
          ∫ x, quotient W v (-h) x * C.indicator (fun y ↦ χ y * ρ y) x := by
  obtain ⟨δ, hδ, C, χ, hC, hCU, hχ, hχc, hχC, hb⟩ :=
    PlaneDifferenceCutoff.exists_flat_cutoff hc hU hs
  have hAL i : MemLp (C.indicator (fun x ↦ χ x * A i x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hA C hC hCU i)
        hC hχ.continuous.continuousOn)
  have hRL : MemLp (C.indicator (fun x ↦ χ x * ρ x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hρ C hC hCU)
        hC hχ.continuous.continuousOn)
  refine ⟨δ, hδ, C, χ, hC, hCU, hχ, hχc, hχC, hAL, hRL, ?_⟩
  intro v h hh W J
  obtain ⟨hV, hW, hVL, ht, hJ⟩ :=
    PlaneCutoffApproximation.difference ψ hψ hc hu w huL hf hv hD hG hd v h
  have hh' : ‖(-h) • v‖ < δ := by simpa only [neg_smul, norm_neg] using hh
  apply PlaneDifferenceDerivative.pass_equation
    (fun n ↦ (hV n).1.differentiable (by norm_num)) hVL hW ht w
    (fun n i ↦ (hJ i).2.1 n) (fun i ↦ (hJ i).1) (fun i ↦ (hJ i).2.2) hAL hRL v (-h)
  intro n
  obtain ⟨hsub, hone⟩ := hb _ (hV n).2.2 v (-h) hh'
  exact PlaneDifferenceCommonSupport.equation _ χ ρ A w hsub
    (fun x hx ↦ (hone x hx).1)
    (H _ (PlaneDifferenceTest.regular (hV n).1 v (-h))
      (PlaneDifferenceTest.compact (hV n).2.1 v (-h)) (hsub.trans hCU))

end SteklovLean.PlaneEnergyDifferenceTest

/-- info: 'SteklovLean.PlaneEnergyDifferenceTest.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneEnergyDifferenceTest.equation
