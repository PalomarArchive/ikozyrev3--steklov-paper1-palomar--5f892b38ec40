module

public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.HalfSpaceBoundaryTestSeparation
public import SteklovLean.HalfSpaceWithinApprox

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceLocalFluxConormal
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- A local natural weak equation identifies the conormal of the SAME
Green data. Interior tests first force the actual divergence correction to
vanish. Boundary tests then give the outward minus normal flux almost
everywhere. Neither divergence vanishing nor a conormal identity is assumed. -/
theorem of_weak_equation {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : ℝ → ℝ) (hR : MemLp R 2 volume) {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        ∫ t, R t * φ (boundaryPoint t)) :
    (∀ᵐ x ∂ν, x ∈ U →
      (∑ i, ∑ j, (A i j x * H j i x + withinPartial (A i j) i x * J j x)) = 0) ∧
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U →
      -(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t) = R t := by
  let D := fun x ↦ ∑ i, ∑ j, (A i j x * H j i x + withinPartial (A i j) i x * J j x)
  let B := fun t ↦ ∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t
  have hDij (i j : Fin 2) : MemLp
      (fun x ↦ A i j x * H j i x + withinPartial (A i j) i x * J j x) 2 ν :=
    ((memLp_restrict_of_continuousOn isClosed_upper (hA i j).continuousOn (hAc i j) ⊤).fun_mul
      (G.second_memLp j i)).add
      ((memLp_withinPartial (hA i j) (hAc i j) i ⊤).fun_mul (G.first_memLp j))
  have hDL : MemLp D 2 ν := by
    refine MemLp.ae_eq (Eventually.of_forall (fun x ↦ ?_))
      (((hDij 0 0).add (hDij 0 1)).add ((hDij 1 0).add (hDij 1 1)))
    simp only [D, Fin.sum_univ_two, Pi.add_apply]
  have hBj (j : Fin 2) : MemLp (fun t ↦ A 0 j (boundaryPoint t) * G.firstTrace j t) 2 volume :=
    (memLp_boundary (hA 0 j).continuousOn (hAc 0 j) ⊤).fun_mul (G.firstTrace_memLp j)
  have hBL : MemLp B 2 volume := by
    refine MemLp.ae_eq (Eventually.of_forall (fun t ↦ ?_)) ((hBj 0).add (hBj 1))
    simp only [B, Fin.sum_univ_two, Pi.add_apply]
  have hgreen (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        -(∫ t, B t * φ (boundaryPoint t)) - ∫ x, D x * φ x ∂ν := by
    simpa only [D, B, Finset.sum_mul] using
      HalfSpaceC1FluxGreen.flux_green G hA (hφ.of_le (by norm_num)).contDiffOn hc
  have hdiv : ∀ᵐ x ∂ν, x ∈ U ∩ openUpperHalfPlane → D x = 0 := by
    apply (hU.inter HalfSpaceWithinApprox.isOpen_upper).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hDL.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    have hz (t : ℝ) : φ (boundaryPoint t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      have hh := (hs ht).2
      change 0 < (boundaryPoint t) 0 at hh
      simp [boundaryPoint] at hh
    have hp := he φ hφ hc (fun _ hx ↦ (hs hx).1)
    have hg := hgreen φ hφ hc
    simp only [hz, mul_zero, integral_zero, neg_zero, zero_sub] at hp hg
    have hd : (∫ x, D x * φ x ∂ν) = 0 := by linarith only [hp, hg]
    simpa only [smul_eq_mul, mul_comm] using hd
  have hup : ∀ᵐ x ∂ν, x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hdivU : ∀ᵐ x ∂ν, x ∈ U → D x = 0 := by
    filter_upwards [hdiv, hup] with x hx hxu hxU
    exact hx ⟨hxU, hxu⟩
  refine ⟨hdivU, ?_⟩
  have hb := HalfSpaceBoundaryTestSeparation.zero_of_tests (hBL.add hR) hU (by
    intro φ hφ hc hs
    have hd : (∫ x, D x * φ x ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hdivU] with x hx
      by_cases hxU : x ∈ U
      · simp only [hx hxU, zero_mul, Pi.zero_apply]
      · simp only [image_eq_zero_of_notMem_tsupport (fun ht ↦ hxU (hs ht)), mul_zero,
          Pi.zero_apply]
    have hg := hgreen φ hφ hc
    rw [hd, sub_zero] at hg
    have hp := he φ hφ hc hs
    have htest := memLp_boundary hφ.continuous.continuousOn hc 2
    have hi := integral_add (hBL.integrable_mul htest) (hR.integrable_mul htest)
    simp only [Pi.mul_apply] at hi
    simp only [Pi.add_apply, add_mul]
    rw [hi]
    linarith only [hp, hg])
  filter_upwards [hb] with t ht htU
  have h := ht htU
  change B t + R t = 0 at h
  change -B t = R t
  linarith only [h]

end SteklovLean.HalfSpaceLocalFluxConormal

/-- info: 'SteklovLean.HalfSpaceLocalFluxConormal.of_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxConormal.of_weak_equation
