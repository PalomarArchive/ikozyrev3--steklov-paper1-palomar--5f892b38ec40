module

public import SteklovLean.HalfSpaceTraceLocality
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceBoundaryTestSeparation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTraceLocality
open HalfSpaceSmoothGreenWitness

/-- Boundary tests extend into any prescribed ambient open neighborhood of
their compact support. Consequently actual local Green pairings determine
an L2 boundary function almost everywhere on that neighborhood. -/
theorem zero_of_tests {b : ℝ → ℝ} (hb : MemLp b 2 volume)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ t, b t * φ (boundaryPoint t)) = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → b t = 0 := by
  have hbd : Continuous boundaryPoint := by
    have h : boundaryPoint = fun t : ℝ ↦ cle.symm (0, t) :=
      funext fun t ↦ (cle_symm_zero_snd t).symm
    rw [h]
    fun_prop
  apply (hU.preimage hbd).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hb.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  intro η hη hηc hs
  have hK : IsCompact (boundaryPoint '' tsupport η) := hηc.image hbd
  have hKU : boundaryPoint '' tsupport η ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hs ht
  obtain ⟨χ, _D, hχ, hc, hsupport, hone, _hnorm, _hD, _hd⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hU hKU
  let φ := fun x ↦ χ x * boundaryLift η x
  have htrace (t : ℝ) : φ (boundaryPoint t) = η t := by
    dsimp only [φ]
    rw [boundaryLift_boundary]
    by_cases ht : t ∈ tsupport η
    · rw [(hone _ (mem_image_of_mem _ ht)).eq_of_nhds, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
  have h := he φ (hχ.mul (boundaryLift_contDiff hη)) hc.mul_right
    (tsupport_mul_subset_left.trans hsupport)
  simpa only [htrace, smul_eq_mul, mul_comm] using h

end SteklovLean.HalfSpaceBoundaryTestSeparation

/-- info: 'SteklovLean.HalfSpaceBoundaryTestSeparation.zero_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryTestSeparation.zero_of_tests
