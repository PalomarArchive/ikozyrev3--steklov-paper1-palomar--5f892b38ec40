module

public import SteklovLean.PlaneWeakEnergyEstimate
public import SteklovLean.PlaneWeakMollifierApproximation

@[expose] public section

/-!
# The plane energy estimate from a genuine weak first-order jet

This module discharges the smooth-approximation inputs of
`PlaneWeakEnergyEstimate.bound` by the canonical global mollifier sequence.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace SteklovLean.PlaneWeakEnergyFromWeakJet

open PlaneDifferenceIntegration WeakDeriv

set_option autoImplicit false

/-- A genuine global weak `H¹` jet supplies its own simultaneous smooth
approximation, so the local difference-quotient energy estimate needs no
separate approximation hypothesis. -/
theorem bound (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    {f ρ : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (w : Fin 2 → ℝ × ℝ)
    (hw : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hKU : K ⊆ U)
    (hρ : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → MemLp ρ 2 (volume.restrict C))
    (A : Fin 2 → ℝ × ℝ → ℝ) (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hA : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → ∀ i,
      MemLp (A i) 2 (volume.restrict C))
    (H : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * A i x) = ∫ x, φ x * ρ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D) (hδa : 0 < δa)
    (hr : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (hflux : ∀ x ∈ tsupport η, ∀ i, A i x = ∑ j : Fin 2, a i j x * G j x)
    (hshift : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ x ∈ tsupport η, ∀ i,
      A i (x + h • w k) = ∑ j : Fin 2, a i j (x + h • w k) * G j (x + h • w k))
    (ha : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ a i j (x + h • w k)) K)
    (hb : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ i j,
      ContinuousOn (quotient (a i j) (w k) h) K)
    (hell : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j (x + h • w k) * ξ j)
    (haB : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w k)) ^ 2) ≤ C)
    (hbB : ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (quotient (a i j) (w k) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D) :
    ∃ Ds : ℝ, 0 < Ds ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ S : Set (ℝ × ℝ),
      IsCompact S ∧ S ⊆ U ∧
      ∀ (k : Fin 2) (h : ℝ), ‖h • w k‖ < δ →
        IntegrableOn
          (fun x ↦ η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) K volume ∧
        κ ^ 2 / 2 *
            (∫ x in K, η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) ≤
          (2 + κ) * B * (∫ x in K, ∑ i : Fin 2, (G i x) ^ 2) +
            ((2 * C + κ) * 4 * D + 2 * κ ^ 2 * Ds) * (∫ x, (G k x) ^ 2) +
              4 * (∫ x in S, (ρ x) ^ 2) := by
  obtain ⟨hu, huL, hv, hD, hd⟩ :=
    PlaneWeakMollifierApproximation.finite_jet hf hG hw
  exact PlaneWeakEnergyEstimate.bound η hη hK hηK hu w huL hf hv hD hG hd
    hU hKU hρ A a hA H κ C B D δa hκ hC hD0 hδa hr hflux hshift ha hb hell haB hbB hdB

end SteklovLean.PlaneWeakEnergyFromWeakJet

/-- info: 'SteklovLean.PlaneWeakEnergyFromWeakJet.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakEnergyFromWeakJet.bound
