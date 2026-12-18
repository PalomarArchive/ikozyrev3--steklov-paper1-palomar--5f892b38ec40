module

public import SteklovLean.PlaneWeakEnergyEstimate
public import SteklovLean.LocalDifferenceWeakDerivative

@[expose] public section

/-!
# Extracting weak second derivatives from a plane energy estimate

This is the compactness closure after the difference-quotient estimate.  On
the region where the cutoff is one, a uniform weighted estimate constructs
all directional weak derivatives of the supplied first-order readings.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators

namespace SteklovLean.PlaneWeakEnergyDerivativeClosure

open PlaneDifferenceIntegration WeakDeriv

set_option autoImplicit false

/-- A positive uniform weighted difference-quotient bound gives genuine local
`L²` weak derivatives of every reading in every supplied direction. -/
theorem exists_derivatives
    (η : ℝ × ℝ → ℝ) {K V : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hV : MeasurableSet V) (hVK : V ⊆ K)
    (hη : ContinuousOn η K) (hone : ∀ x ∈ V, η x = 1)
    {G : Fin 2 → ℝ × ℝ → ℝ} (hG : ∀ i, MemLp (G i) 2 volume)
    (w : Fin 2 → ℝ × ℝ) (δ c R : ℝ)
    (hδ : 0 < δ) (hc : 0 < c) (hR : 0 ≤ R)
    (hshift : ∀ (k : Fin 2) (h : ℝ), 0 < h → ‖h • w k‖ < δ →
      ∀ x ∈ V, x + h • w k ∈ K)
    (hb : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δ →
      IntegrableOn
        (fun x ↦ η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) K volume ∧
      c * (∫ x in K,
        η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) ≤ R) :
    ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i k,
      MemLp (J i k) 2 (volume.restrict V) ∧
      (∫ x in V, (J i k x) ^ 2) ≤ R / c ∧
      HasWeakLineDerivAtOnLocallyL2 volume (G i) (J i k) (w k) V := by
  have hB : 0 ≤ R / c := div_nonneg hR hc.le
  have hex (i k : Fin 2) : ∃ g : ℝ × ℝ → ℝ,
      MemLp g 2 (volume.restrict V) ∧
      (∫ x in V, (g x) ^ 2) ≤ R / c ∧
      HasWeakLineDerivAtOnLocallyL2 volume (G i) g (w k) V := by
    apply LocalDifferenceWeakDerivative.exists_derivative hV hK hVK (G i) ((hG i).restrict K)
      (w k) δ (R / c) hδ hB (hshift k)
    intro h _ hh
    have hq (j : Fin 2) := (PlaneDifferenceIntegration.memLp (hG j) (w k) h).restrict K
    obtain ⟨hint, hinterior⟩ := PlaneWeakEnergyEstimate.interior η hK hη hV hVK hone
      (fun j ↦ quotient (G j) (w k) h) hq
    have hqiV : MemLp (quotient (G i) (w k) h) 2 (volume.restrict V) :=
      (hq i).mono_measure (Measure.restrict_mono hVK le_rfl)
    have hsingle :
        (∫ x in V, (quotient (G i) (w k) h x) ^ 2) ≤
          ∫ x in V, ∑ j : Fin 2, (quotient (G j) (w k) h x) ^ 2 := by
      apply integral_mono_ae hqiV.integrable_sq hint
      exact Eventually.of_forall fun x ↦ Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (quotient (G j) (w k) h x)) (Finset.mem_univ i)
    have hweighted := (hb k h hh).2
    apply hsingle.trans
    apply hinterior.trans
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hweighted)
  choose J hJ using hex
  exact ⟨J, hJ⟩

end SteklovLean.PlaneWeakEnergyDerivativeClosure

/-- info: 'SteklovLean.PlaneWeakEnergyDerivativeClosure.exists_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakEnergyDerivativeClosure.exists_derivatives
