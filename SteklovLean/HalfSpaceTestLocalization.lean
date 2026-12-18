module

public import SteklovLean.HalfSpaceWithinGreen
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceTestLocalization
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

/-- Actual within partials vanish outside the scalar's topological support,
including at boundary points; no ambient regularity is needed. -/
theorem derivative_zero (φ : CoordinatePlane → ℝ) (i : Fin 2) {x : CoordinatePlane}
    (hx : x ∉ tsupport φ) : withinPartial φ i x = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [withinPartial, he.fderivWithin_eq_of_nhds]

/-- A localized L2 coefficient can replace the raw coefficient and extend a
supported test pairing from the actual chart image to the whole half-plane. -/
theorem pairing (φ t A B : CoordinatePlane → ℝ) {D : Set CoordinatePlane}
    (hD : MeasurableSet D) (hDU : D ⊆ upperHalfPlane)
    (hs : tsupport φ ∩ upperHalfPlane ⊆ D)
    (ht0 : ∀ x ∉ tsupport φ, t x = 0)
    (he : ∀ x ∈ tsupport φ ∩ upperHalfPlane, A x = B x)
    (ht : MemLp t 2 (volume.restrict upperHalfPlane))
    (hB : MemLp B 2 (volume.restrict upperHalfPlane)) :
    Integrable (fun x ↦ A x * t x) (volume.restrict D) ∧
    Integrable (fun x ↦ B x * t x) (volume.restrict upperHalfPlane) ∧
    (∫ x in D, A x * t x) = ∫ x in upperHalfPlane, B x * t x := by
  have hbt := hB.integrable_mul ht
  have heq : (fun x ↦ A x * t x) =ᵐ[volume.restrict D] (fun x ↦ B x * t x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    by_cases hφ : x ∈ tsupport φ
    · rw [he x ⟨hφ, hDU hx⟩]
    · rw [ht0 x hφ, mul_zero, mul_zero]
  have hbd : Integrable (fun x ↦ B x * t x) (volume.restrict D) :=
    hbt.mono_measure (Measure.restrict_mono hDU le_rfl)
  refine ⟨hbd.congr heq.symm, hbt, (integral_congr_ae heq).trans ?_⟩
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_upperHalfPlane.nullMeasurableSet hDU
  apply Filter.Eventually.of_forall
  intro x hx
  rw [ht0 x (fun hφ ↦ hx.2 (hs ⟨hφ, hx.1⟩)), mul_zero]

/-- Both derivative flux pairings and the load pairing localize with exact
integral equality and proved integrability for a compact C1 half-plane test. -/
theorem test_pairings {φ : CoordinatePlane → ℝ}
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hc : HasCompactSupport φ)
    {D : Set CoordinatePlane} (hD : MeasurableSet D) (hDU : D ⊆ upperHalfPlane)
    (hs : tsupport φ ∩ upperHalfPlane ⊆ D)
    (A B : Fin 2 → CoordinatePlane → ℝ) (R S : CoordinatePlane → ℝ)
    (he : ∀ i, ∀ x ∈ tsupport φ ∩ upperHalfPlane, A i x = B i x)
    (hr : ∀ x ∈ tsupport φ ∩ upperHalfPlane, R x = S x)
    (hB : ∀ i, MemLp (B i) 2 (volume.restrict upperHalfPlane))
    (hS : MemLp S 2 (volume.restrict upperHalfPlane)) :
    (∀ i, Integrable (fun x ↦ A i x * withinPartial φ i x) (volume.restrict D) ∧
      Integrable (fun x ↦ B i x * withinPartial φ i x) (volume.restrict upperHalfPlane) ∧
      (∫ x in D, A i x * withinPartial φ i x) =
        ∫ x in upperHalfPlane, B i x * withinPartial φ i x) ∧
    Integrable (fun x ↦ R x * φ x) (volume.restrict D) ∧
    Integrable (fun x ↦ S x * φ x) (volume.restrict upperHalfPlane) ∧
    (∫ x in D, R x * φ x) = ∫ x in upperHalfPlane, S x * φ x := by
  constructor
  · intro i
    exact pairing φ (withinPartial φ i) (A i) (B i) hD hDU hs
      (fun x hx ↦ derivative_zero φ i hx) (he i) (memLp_withinPartial hφ hc i 2) (hB i)
  · exact pairing φ φ R S hD hDU hs
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hr
      (memLp_restrict_of_continuousOn isClosed_upper hφ.continuousOn hc 2) hS

/-- The whole weak equation transfers to half-plane L2 coefficients once they
agree with the actual coefficients on the supported test. -/
theorem equation {φ : CoordinatePlane → ℝ}
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hc : HasCompactSupport φ)
    {D : Set CoordinatePlane} (hD : MeasurableSet D) (hDU : D ⊆ upperHalfPlane)
    (hs : tsupport φ ∩ upperHalfPlane ⊆ D)
    (A B : Fin 2 → CoordinatePlane → ℝ) (R S : CoordinatePlane → ℝ)
    (he : ∀ i, ∀ x ∈ tsupport φ ∩ upperHalfPlane, A i x = B i x)
    (hr : ∀ x ∈ tsupport φ ∩ upperHalfPlane, R x = S x)
    (hB : ∀ i, MemLp (B i) 2 (volume.restrict upperHalfPlane))
    (hS : MemLp S 2 (volume.restrict upperHalfPlane))
    (h : (∫ x in D, ∑ i : Fin 2, A i x * withinPartial φ i x) = ∫ x in D, R x * φ x) :
    Integrable (fun x ↦ ∑ i : Fin 2, B i x * withinPartial φ i x) (volume.restrict upperHalfPlane) ∧
    Integrable (fun x ↦ S x * φ x) (volume.restrict upperHalfPlane) ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, B i x * withinPartial φ i x) =
      ∫ x in upperHalfPlane, S x * φ x := by
  obtain ⟨hp, hload⟩ := test_pairings hφ hc hD hDU hs A B R S he hr hB hS
  have hi := ((hp 0).2.1).add ((hp 1).2.1)
  change Integrable (fun x ↦ B 0 x * withinPartial φ 0 x + B 1 x * withinPartial φ 1 x)
    (volume.restrict upperHalfPlane) at hi
  refine ⟨by simpa only [Fin.sum_univ_two, Pi.add_apply] using hi, hload.2.1, ?_⟩
  simp only [Fin.sum_univ_two] at h ⊢
  rw [integral_add (hp 0).1 (hp 1).1, (hp 0).2.2, (hp 1).2.2, hload.2.2] at h
  rw [integral_add (hp 0).2.1 (hp 1).2.1]
  exact h

end SteklovLean.HalfSpaceTestLocalization

/-- info: 'SteklovLean.HalfSpaceTestLocalization.derivative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTestLocalization.derivative_zero

/-- info: 'SteklovLean.HalfSpaceTestLocalization.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTestLocalization.pairing

/-- info: 'SteklovLean.HalfSpaceTestLocalization.test_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTestLocalization.test_pairings

/-- info: 'SteklovLean.HalfSpaceTestLocalization.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTestLocalization.equation
