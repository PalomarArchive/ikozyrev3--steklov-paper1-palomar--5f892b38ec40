module

public import SteklovLean.PlaneDifferenceDerivative
public import SteklovLean.PlaneDifferenceCutoff
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.PlaneWeakDifferenceLimit
open PlaneDifferenceIntegration

/-- Local L2 coefficients and the original smooth-test equation suffice to
pass to differences of a common compact H1 approximation. The common cutoff,
its buffer and the positive displacement allowance are all constructed. -/
theorem equation {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : Fin 2 → ℝ × ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ)
    (hA : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → ∀ i, MemLp (A i) 2 (volume.restrict C))
    (hρ : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → MemLp ρ 2 (volume.restrict C))
    (H : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * A i x) = ∫ x, φ x * ρ x)
    (u : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (G : Fin 2 → ℝ × ℝ → ℝ)
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (hs : ∀ n, tsupport (u n) ⊆ K)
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
        (∑ i : Fin 2, ∫ x, quotient (G i) v h x * C.indicator (fun y ↦ χ y * A i y) x) =
          ∫ x, quotient f v h x * C.indicator (fun y ↦ χ y * ρ y) x := by
  obtain ⟨δ, hδ, C, χ, hC, hCU, hχ, hc, hχC, hb⟩ :=
    PlaneDifferenceCutoff.exists_flat_cutoff hK hU hKU
  have hAL (i : Fin 2) : MemLp (C.indicator (fun x ↦ χ x * A i x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hA C hC hCU i) hC hχ.continuous.continuousOn)
  have hρL : MemLp (C.indicator (fun x ↦ χ x * ρ x)) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hρ C hC hCU) hC hχ.continuous.continuousOn)
  refine ⟨δ, hδ, C, χ, hC, hCU, hχ, hc, hχC, hAL, hρL, ?_⟩
  intro v h hh
  apply PlaneDifferenceDerivative.pass_equation (fun n ↦ (hu n).differentiable (by norm_num))
    huL hf hv w hD hG hd hAL hρL v h
  intro n
  have huC : HasCompactSupport (u n) := hK.of_isClosed_subset (isClosed_tsupport _) (hs n)
  obtain ⟨hsub, hone⟩ := hb (u n) (hs n) v h hh
  exact PlaneDifferenceCommonSupport.equation (quotient (u n) v h) χ ρ A w hsub
    (fun x hx ↦ (hone x hx).1)
    (H _ (PlaneDifferenceTest.regular (hu n) v h) (PlaneDifferenceTest.compact huC v h)
      (hsub.trans hCU))

end SteklovLean.PlaneWeakDifferenceLimit

/-- info: 'SteklovLean.PlaneWeakDifferenceLimit.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakDifferenceLimit.equation
