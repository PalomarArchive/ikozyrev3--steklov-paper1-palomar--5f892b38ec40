module

public import SteklovLean.PlaneWeakEnergyFromWeakJet
public import SteklovLean.PlaneWeakEnergyDerivativeClosure

@[expose] public section

/-!
# Local H² closure for a plane weak divergence equation

This module composes the canonical weak-jet mollification, the full variable
coefficient energy estimate, and weak compactness of difference quotients.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace SteklovLean.PlaneWeakDivergenceH2

open PlaneDifferenceIntegration WeakDeriv

set_option autoImplicit false

/-- A genuine weak first-order jet satisfying a uniformly elliptic local
divergence equation has all local second weak derivatives.  The conclusion
contains the constructed derivatives and a common `L²` bound; no smooth
approximation or candidate Hessian is an input. -/
theorem exists_second_derivatives
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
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
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (k : Fin 2) (h : ℝ), 0 < h → ‖h • w k‖ < δg →
      ∀ x ∈ V, x + h • w k ∈ K) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧
      ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i k,
        MemLp (J i k) 2 (volume.restrict V) ∧
        (∫ x in V, (J i k x) ^ 2) ≤ R ∧
        HasWeakLineDerivAtOnLocallyL2 volume (G i) (J i k) (w k) V := by
  obtain ⟨Ds, hDs, δe, hδe, S, hS, hSU, henergy⟩ :=
    PlaneWeakEnergyFromWeakJet.bound η hη hK hηK hf hG w hw hU hKU hρ A a hA H
      κ C B D δa hκ hC hD0 hδa hr hflux hshift ha hb hell haB hbB hdB
  let rhs : Fin 2 → ℝ := fun k ↦
    (2 + κ) * B * (∫ x in K, ∑ i : Fin 2, (G i x) ^ 2) +
      ((2 * C + κ) * 4 * D + 2 * κ ^ 2 * Ds) * (∫ x, (G k x) ^ 2) +
        4 * (∫ x in S, (ρ x) ^ 2)
  have hrhs (k : Fin 2) : 0 ≤ rhs k := by
    have hz : ‖(0 : ℝ) • w k‖ < δe := by simpa using hδe
    have he := (henergy k 0 hz).2
    have hi : 0 ≤ ∫ x in K,
        η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) 0 x) ^ 2 :=
      integral_nonneg_of_ae (Eventually.of_forall fun x ↦ by positivity)
    have hc0 : 0 ≤ κ ^ 2 / 2 := by positivity
    exact (mul_nonneg hc0 hi).trans (by simpa only [rhs] using he)
  let R0 : ℝ := ∑ k : Fin 2, rhs k
  have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun k _ ↦ hrhs k
  have hrhsR (k : Fin 2) : rhs k ≤ R0 :=
    Finset.single_le_sum (fun j _ ↦ hrhs j) (Finset.mem_univ k)
  let δ := min δe δg
  have hδ : 0 < δ := lt_min hδe hδg
  have henergy' (k : Fin 2) (h : ℝ) (hh : ‖h • w k‖ < δ) :
      IntegrableOn
        (fun x ↦ η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) K volume ∧
      (κ ^ 2 / 2) *
          (∫ x in K, η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) ≤ R0 := by
    obtain ⟨hi, he⟩ := henergy k h (lt_of_lt_of_le hh (min_le_left _ _))
    have herhs : (κ ^ 2 / 2) *
        (∫ x in K, η x ^ 2 * ∑ i : Fin 2, (quotient (G i) (w k) h x) ^ 2) ≤ rhs k := by
      simpa only [rhs] using he
    exact ⟨hi, herhs.trans (hrhsR k)⟩
  obtain ⟨J, hJ⟩ := PlaneWeakEnergyDerivativeClosure.exists_derivatives
    η hK hV hVK hη.continuous.continuousOn hone hG w δ (κ ^ 2 / 2) R0 hδ
      (by positivity) hR0
      (fun k h hh hnorm x hx ↦ hinnerShift k h hh
        (lt_of_lt_of_le hnorm (min_le_right _ _)) x hx)
      henergy'
  refine ⟨δ, R0 / (κ ^ 2 / 2), hδ, div_nonneg hR0 (by positivity), J, ?_⟩
  exact hJ

end SteklovLean.PlaneWeakDivergenceH2

/-- info: 'SteklovLean.PlaneWeakDivergenceH2.exists_second_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakDivergenceH2.exists_second_derivatives
