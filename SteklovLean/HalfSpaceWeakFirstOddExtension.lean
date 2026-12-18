module

public import SteklovLean.HalfSpaceWeakFirstGreen
public import SteklovLean.HalfSpaceDirichletOddExtension

@[expose] public section

/-!
# Odd extension of first-order half-space data

The `W¹,²` analogue of the existing Green-jet odd extension.  A zero value
trace is the only seam condition needed for the odd value and its two first
weak derivatives.  No second derivative is assumed.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstOddExtension

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen
open HalfSpaceSmoothGreenWitness HalfSpaceDirichletOddExtension
open HalfSpaceWeakTraceOperator

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Transport the lower-half value pairing to the upper half and apply the
first-order Green identity. -/
theorem lower_value_deriv_green (data : Approx f g) {r : ℝ} (hr : 0 < r)
    (i : Fin 2) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, f (normalRescale r x) * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict openLowerHalfPlane) =
      jacobianDirectionScale r i *
        (-(if i = 0 then boundaryPairing (trace data) φ else 0) -
          ∫ y, g i y * pullbackTest r φ y
            ∂(volume.restrict upperHalfPlane)) := by
  rw [integral_comp_mul_fderiv_axis_restrict_openLower hr data.value_memLp
      hφ hφc i,
    firstGreen data i (contDiff_pullbackTest hφ)
      (hasCompactSupport_pullbackTest hr.ne' hφc),
    boundaryPairing_pullbackTest]

/-- Odd extension closes both first weak derivatives across the seam from a
zero first-order value trace. -/
theorem odd_global_weak_first (data : Approx f g)
    (hvalue : trace data = (0 : L2bd)) (i : Fin 2) :
    WeakDeriv.HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (oddExtendValue f) (oddExtendFirst g i) (coordinateAxis i) := by
  intro φ hφ hφc
  have hdmem : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2
      (volume : Measure CoordinatePlane) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hbvalue : boundaryPairing (trace data) φ = 0 := by
    rw [hvalue, boundaryPairing]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht
    simp [ht]
  have hintLHS : Integrable
      (fun x ↦ oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)) volume :=
    (memLp_oddJetExtension 0 data.value_memLp).integrable_mul hdmem
  have hintRHS : Integrable (fun x ↦ oddExtendFirst g i x * φ x) volume :=
    (memLp_oddJetExtension (normalMultiplicity₁ i)
      (data.first_memLp i)).integrable_mul hφmem
  have hUpperL :
      ∫ x, oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [show oddExtendValue f x = f x by
      exact oddJetExtension_of_mem_upper 0 f hx]
  have hLowerL :
      ∫ x, oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient 0 *
          ∫ x, f (normalRescale 1 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendValue f x = oddLowerJet 0 f x by
      exact oddJetExtension_of_mem_lower 0 f hx]
    simp only [oddLowerJet]
    ring
  have hUpperR :
      ∫ x, oddExtendFirst g i x * φ x
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    exact congrArg (fun t ↦ t * φ x) (oddJetExtension_of_mem_upper _ _ hx)
  have hLowerR :
      ∫ x, oddExtendFirst g i x * φ x
          ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient (normalMultiplicity₁ i) *
          ∫ x, g i (normalRescale 1 x) * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendFirst g i x =
        oddLowerJet (normalMultiplicity₁ i) (g i) x by
      exact oddJetExtension_of_mem_lower _ _ hx]
    simp only [oddLowerJet]
    ring
  rw [integral_split_upper_lower hintLHS,
    integral_split_upper_lower hintRHS, hUpperL,
    firstGreen data i hφ hφc, hLowerL,
    lower_value_deriv_green data one_pos i hφ hφc, hUpperR, hLowerR,
    integral_comp_mul_restrict_openLower one_pos (data.first_memLp i)
      hφ.continuous]
  fin_cases i <;>
    simp [oddCoefficient, normalMultiplicity₁, jacobianDirectionScale,
      hbvalue, pullbackTest, normalRescaleCLM] <;> ring

end SteklovLean.HalfSpaceWeakFirstOddExtension

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceWeakFirstOddExtension.lower_value_deriv_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstOddExtension.lower_value_deriv_green

/-- info: 'SteklovLean.HalfSpaceWeakFirstOddExtension.odd_global_weak_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstOddExtension.odd_global_weak_first

end AxiomCheck
