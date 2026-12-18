module

public import SteklovLean.HalfSpaceWeakGreenTests

@[expose] public section

/-! # C1 coefficient flux in the existing half-plane Green formula
The coefficients need regularity only within the closed physical half-plane.
Their product with a compact test is admissible by the proved weak-test
extension. The boundary term uses the original first traces of the given
Green data, and the derivative term contains the actual within derivatives.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal BigOperators
namespace SteklovLean.HalfSpaceC1FluxGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWeakGreenTests

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  (G : UpperGreenW22Data f g h)
  {a φ : CoordinatePlane → ℝ}

/-- The actual within derivative satisfies Leibniz on the closed half-plane. -/
theorem withinPartial_mul (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinPartial (fun y ↦ a y * φ y) i x =
      a x * withinPartial φ i x + withinPartial a i x * φ x := by
  have H := ((ha.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.mul
    (hφ.differentiableOn one_ne_zero x hx).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_upper x hx)
  change fderivWithin ℝ (fun y ↦ a y * φ y) upperHalfPlane x = _ at H
  simp only [withinPartial, H, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Every term in coefficient-weighted Green has genuine integrability. -/
theorem row_pairings (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) (j i : Fin 2) :
    Integrable (fun x ↦ a x * g j x * withinPartial φ i x) (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ a x * h j i x * φ x) (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ withinPartial a i x * g j x * φ x) (volume.restrict upperHalfPlane) ∧
      Integrable (fun t ↦ a (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t)) volume := by
  have hL := (G.first_memLp j).integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      (ha.continuousOn.mul (continuousOn_withinPartial hφ i))
      (hasCompactSupport_withinPartial hφc i).mul_left 2)
  have hR := (G.second_memLp j i).integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      (ha.continuousOn.mul hφ.continuousOn) hφc.mul_left 2)
  have hD := (G.first_memLp j).integrable_mul
    (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      ((continuousOn_withinPartial ha i).mul hφ.continuousOn) hφc.mul_left 2)
  have hB := (G.firstTrace_memLp j).integrable_mul
    (memLp_boundary (ha.continuousOn.mul hφ.continuousOn) hφc.mul_left 2)
  refine ⟨hL.congr (.of_forall fun x ↦ ?_), hR.congr (.of_forall fun x ↦ ?_),
    hD.congr (.of_forall fun x ↦ ?_), hB.congr (.of_forall fun t ↦ ?_)⟩ <;>
    simp only [Pi.mul_apply] <;> ring

/-- Green for one flux coefficient, with its actual derivative correction
and the unchanged first trace at the physical boundary. -/
theorem row_green (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) (j i : Fin 2) :
    (∫ x, a x * g j x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then ∫ t, a (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t) else 0) -
        ∫ x, (a x * h j i x + withinPartial a i x * g j x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have H := upperSecondGreen_within G j i (ha.mul hφ) hφc.mul_left
  have hi := row_pairings G ha hφ hφc j i
  have hL : (∫ x, g j x * withinPartial (fun y ↦ a y * φ y) i x
      ∂(volume.restrict upperHalfPlane)) =
      (∫ x, a x * g j x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) +
        ∫ x, withinPartial a i x * g j x * φ x ∂(volume.restrict upperHalfPlane) := by
    rw [← integral_add hi.1 hi.2.2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial_mul ha hφ i hx]
    ring
  have hR : (∫ x, h j i x * (a x * φ x) ∂(volume.restrict upperHalfPlane)) =
      ∫ x, a x * h j i x * φ x ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    exact .of_forall fun x ↦ by ring
  have hB : boundaryPairing (G.firstTrace j) (fun x ↦ a x * φ x) =
      ∫ t, a (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t) := by
    apply integral_congr_ae
    exact .of_forall fun t ↦ by ring
  have hsum : (∫ x, (a x * h j i x + withinPartial a i x * g j x) * φ x
      ∂(volume.restrict upperHalfPlane)) =
      (∫ x, a x * h j i x * φ x ∂(volume.restrict upperHalfPlane)) +
        ∫ x, withinPartial a i x * g j x * φ x ∂(volume.restrict upperHalfPlane) := by
    simp only [add_mul]
    exact integral_add hi.2.1 hi.2.2.1
  rw [hL, hR, hB] at H
  rw [hsum]
  linarith only [H]

variable {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The full flux, its divergence correction and its physical normal row
have integrable pairings with a compact one-sided C1 test. -/
theorem flux_pairings (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ∑ i, ∑ j, A i j x * g j x * withinPartial φ i x)
      (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ ∑ i, ∑ j,
        (A i j x * h j i x + withinPartial (A i j) i x * g j x) * φ x)
        (volume.restrict upperHalfPlane) ∧
      Integrable (fun t ↦ ∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t))
        volume := by
  have hi (i j : Fin 2) := row_pairings G (hA i j) hφ hφc j i
  refine ⟨integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ (hi i j).1)),
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ ?_)),
    integrable_finsetSum _ (fun j _ ↦ (hi 0 j).2.2.2)⟩
  apply ((hi i j).2.1.add (hi i j).2.2.1).congr
  exact .of_forall fun x ↦ by simp only [Pi.add_apply, add_mul]

/-- The full coefficient-weighted Green identity, including the outward
normal minus sign and all within-derivative corrections. -/
theorem flux_green (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    (∫ x, ∑ i, ∑ j, A i j x * g j x * withinPartial φ i x
      ∂(volume.restrict upperHalfPlane)) =
      -(∫ t, ∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t * φ (boundaryPoint t)) -
        ∫ x, ∑ i, ∑ j,
          (A i j x * h j i x + withinPartial (A i j) i x * g j x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have hi (i j : Fin 2) := row_pairings G (hA i j) hφ hφc j i
  have hd (i j : Fin 2) : Integrable
      (fun x ↦ (A i j x * h j i x + withinPartial (A i j) i x * g j x) * φ x)
      (volume.restrict upperHalfPlane) := by
    apply ((hi i j).2.1.add (hi i j).2.2.1).congr
    exact .of_forall fun x ↦ by simp only [Pi.add_apply, add_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ (hi i j).1)),
    integral_finsetSum _ (fun j _ ↦ (hi 0 j).2.2.2),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hd i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ (hi _ j).1),
    integral_finsetSum _ (fun j _ ↦ hd _ j), row_green G (hA _ _) hφ hφc]
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false]
  ring

end SteklovLean.HalfSpaceC1FluxGreen

/-- info: 'SteklovLean.HalfSpaceC1FluxGreen.withinPartial_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1FluxGreen.withinPartial_mul

/-- info: 'SteklovLean.HalfSpaceC1FluxGreen.row_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1FluxGreen.row_pairings

/-- info: 'SteklovLean.HalfSpaceC1FluxGreen.row_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1FluxGreen.row_green

/-- info: 'SteklovLean.HalfSpaceC1FluxGreen.flux_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1FluxGreen.flux_pairings

/-- info: 'SteklovLean.HalfSpaceC1FluxGreen.flux_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1FluxGreen.flux_green
