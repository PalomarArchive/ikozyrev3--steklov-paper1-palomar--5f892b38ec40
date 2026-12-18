module

public import SteklovLean.HalfSpaceTestLocalization

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.RobinTestLocalization
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

/-- Boundary pairings extend to the whole line when the localized L2
coefficient agrees wherever the test has nonzero boundary value. -/
theorem boundary_pairing {φ : CoordinatePlane → ℝ}
    (hφ : ContinuousOn φ upperHalfPlane) (hc : HasCompactSupport φ)
    {D : Set ℝ} (hD : MeasurableSet D)
    (hs : ∀ t, φ (boundaryPoint t) ≠ 0 → t ∈ D)
    (A B : ℝ → ℝ) (he : ∀ t, φ (boundaryPoint t) ≠ 0 → A t = B t)
    (hB : MemLp B 2 volume) :
    Integrable (fun t ↦ A t * φ (boundaryPoint t)) (volume.restrict D) ∧
    Integrable (fun t ↦ B t * φ (boundaryPoint t)) volume ∧
    (∫ t in D, A t * φ (boundaryPoint t)) = ∫ t, B t * φ (boundaryPoint t) := by
  have hi := hB.integrable_mul (memLp_boundary hφ hc 2)
  have heq : D.indicator (fun t ↦ A t * φ (boundaryPoint t)) =
      fun t ↦ B t * φ (boundaryPoint t) := by
    funext t
    by_cases ht : φ (boundaryPoint t) = 0
    · by_cases htD : t ∈ D <;> simp [indicator_of_mem, indicator_of_notMem, htD, ht]
    · rw [indicator_of_mem (hs t ht), he t ht]
  refine ⟨(integrable_indicator_iff hD).mp (heq.symm ▸ hi), hi, ?_⟩
  rw [← integral_indicator hD, heq]

/-- The natural Robin equation localizes both the bulk flux and the two
boundary terms, with exact integral equality and no zero boundary condition. -/
theorem equation {φ : CoordinatePlane → ℝ}
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hc : HasCompactSupport φ)
    {D : Set CoordinatePlane} (hD : MeasurableSet D) (hDU : D ⊆ upperHalfPlane)
    (hs : tsupport φ ∩ upperHalfPlane ⊆ D)
    {P : Set ℝ} (hP : MeasurableSet P)
    (hp : ∀ t, φ (boundaryPoint t) ≠ 0 → t ∈ P)
    (A B : Fin 2 → CoordinatePlane → ℝ) (m r M R : ℝ → ℝ)
    (he : ∀ i, ∀ x ∈ tsupport φ ∩ upperHalfPlane, A i x = B i x)
    (hm : ∀ t, φ (boundaryPoint t) ≠ 0 → m t = M t)
    (hr : ∀ t, φ (boundaryPoint t) ≠ 0 → r t = R t)
    (hB : ∀ i, MemLp (B i) 2 (volume.restrict upperHalfPlane))
    (hM : MemLp M 2 volume) (hR : MemLp R 2 volume)
    (H : (∫ x in D, ∑ i : Fin 2, A i x * withinPartial φ i x) +
      (∫ t in P, m t * φ (boundaryPoint t)) = ∫ t in P, r t * φ (boundaryPoint t)) :
    Integrable (fun x ↦ ∑ i : Fin 2, B i x * withinPartial φ i x)
      (volume.restrict upperHalfPlane) ∧
    Integrable (fun t ↦ M t * φ (boundaryPoint t)) volume ∧
    Integrable (fun t ↦ R t * φ (boundaryPoint t)) volume ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, B i x * withinPartial φ i x) +
      (∫ t, M t * φ (boundaryPoint t)) = ∫ t, R t * φ (boundaryPoint t) := by
  have hbulk (i : Fin 2) := HalfSpaceTestLocalization.pairing φ (withinPartial φ i)
    (A i) (B i) hD hDU hs (fun x hx ↦ HalfSpaceTestLocalization.derivative_zero φ i hx)
    (he i) (memLp_withinPartial hφ hc i 2) (hB i)
  have hmass := boundary_pairing hφ.continuousOn hc hP hp m M hm hM
  have hload := boundary_pairing hφ.continuousOn hc hP hp r R hr hR
  have hi : Integrable (fun x ↦ B 0 x * withinPartial φ 0 x +
      B 1 x * withinPartial φ 1 x) (volume.restrict upperHalfPlane) :=
    (hbulk 0).2.1.add (hbulk 1).2.1
  refine ⟨by simpa only [Fin.sum_univ_two] using hi, hmass.2.1, hload.2.1, ?_⟩
  simp only [Fin.sum_univ_two] at H ⊢
  rw [integral_add (hbulk 0).1 (hbulk 1).1,
    (hbulk 0).2.2, (hbulk 1).2.2, hmass.2.2, hload.2.2] at H
  rw [integral_add (hbulk 0).2.1 (hbulk 1).2.1]
  exact H

end SteklovLean.RobinTestLocalization

/-- info: 'SteklovLean.RobinTestLocalization.boundary_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinTestLocalization.boundary_pairing

/-- info: 'SteklovLean.RobinTestLocalization.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinTestLocalization.equation
