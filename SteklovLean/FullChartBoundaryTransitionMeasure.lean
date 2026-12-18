module

public import SteklovLean.FullChartBoundaryTransition
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
# Genuine change of boundary parameter measure between physical charts

The actual geometric transition has a smooth inverse on its real open
overlap. It preserves null sets in both directions. The ordinary line
Lebesgue measure used by the local traces transforms by its actual absolute
derivative. This is the parameter-measure step; the induced boundary length
density and the compatibility of the weak traces are separate obligations.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTransitionMeasure

open FullChartBoundaryTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hw in
/-- The genuine overlap maps onto the genuine reverse overlap. -/
theorem image_overlap :
    transition e z w c d '' overlap e z c d = overlap e w d c :=
  (transitionHomeomorph e z w c d hz hw).image_source_eq_target

include hz in
/-- Actual parameter changes carry every null subset of their source to
a null set, including sets which have not been assumed measurable. -/
theorem image_null {S : Set ℝ} (hS : S ⊆ overlap e z c d) (hzero : volume S = 0) :
    volume (transition e z w c d '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun t ht ↦ ((contDiffAt_transition e z w c d hz (hS ht)).differentiableAt
      (by simp)).differentiableWithinAt) hzero

include hz hw in
/-- A null exceptional set on the second chart remains null when read
through the first chart. This uses the proved smooth reverse transition. -/
theorem preimage_null {A : Set ℝ} (hA : volume (A ∩ overlap e w d c) = 0) :
    volume ((transition e z w c d) ⁻¹' A ∩ overlap e z c d) = 0 := by
  have he : (transition e z w c d) ⁻¹' A ∩ overlap e z c d =
      transition e w z d c '' (A ∩ overlap e w d c) := by
    ext t
    constructor
    · intro ht
      exact ⟨transition e z w c d t,
        ⟨ht.1, transition_mem_overlap e z w c d hz hw ht.2⟩,
        transition_inverse e z w c d hz hw ht.2⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by simpa only [mem_preimage, transition_inverse e w z d c hw hz hs.2] using hs.1,
        transition_mem_overlap e w z d c hw hz hs.2⟩
  rw [he]
  exact image_null e w z d c hw (fun _ ht ↦ ht.2) hA

include hz hw in
/-- Almost-everywhere equality of real boundary parameter representatives
is respected by an actual distinct-chart pullback. -/
theorem ae_eq_pullback {A : Type*} {f g : ℝ → A}
    (h : f =ᵐ[volume.restrict (overlap e w d c)] g) :
    (f ∘ transition e z w c d) =ᵐ[volume.restrict (overlap e z c d)]
      (g ∘ transition e z w c d) := by
  rw [Filter.EventuallyEq, ae_iff,
    Measure.restrict_apply' (isOpen_overlap e w d c hw).measurableSet] at h
  rw [Filter.EventuallyEq, ae_iff,
    Measure.restrict_apply' (isOpen_overlap e z c d hz).measurableSet]
  exact preimage_null e z w c d hz hw h

include hz hw in
/-- The actual absolute Jacobian gives the exact nonnegative integral
change of variables on the physical parameter overlap. -/
theorem lintegral_change (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in overlap e w d c, f s =
      ∫⁻ t in overlap e z c d,
        ENNReal.ofReal |deriv (transition e z w c d) t| * f (transition e z w c d t) := by
  rw [← image_overlap e z w c d hz hw]
  exact lintegral_image_eq_lintegral_abs_deriv_mul
    (isOpen_overlap e z c d hz).measurableSet
    (fun t ht ↦ ((contDiffAt_transition e z w c d hz ht).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt)
    (transitionHomeomorph e z w c d hz hw).injOn f

include hz hw in
/-- Integrability transforms with the actual absolute derivative. -/
theorem integrableOn_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    IntegrableOn f (overlap e w d c) ↔
      IntegrableOn (fun t ↦ |deriv (transition e z w c d) t| • f (transition e z w c d t))
        (overlap e z c d) := by
  rw [← image_overlap e z w c d hz hw]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul
    (isOpen_overlap e z c d hz).measurableSet
    (fun t ht ↦ ((contDiffAt_transition e z w c d hz ht).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt)
    (transitionHomeomorph e z w c d hz hw).injOn f

include hz hw in
/-- The actual parameter transition satisfies the Bochner integral formula. -/
theorem integral_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    ∫ s in overlap e w d c, f s =
      ∫ t in overlap e z c d,
        |deriv (transition e z w c d) t| • f (transition e z w c d t) := by
  rw [← image_overlap e z w c d hz hw]
  exact integral_image_eq_integral_abs_deriv_smul
    (isOpen_overlap e z c d hz).measurableSet
    (fun t ht ↦ ((contDiffAt_transition e z w c d hz ht).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt)
    (transitionHomeomorph e z w c d hz hw).injOn f

end SteklovLean.FullChartBoundaryTransitionMeasure

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.image_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.image_overlap

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.image_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.image_null

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.preimage_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.preimage_null

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.ae_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.ae_eq_pullback

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.lintegral_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.lintegral_change

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.integrableOn_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.integrableOn_change

/-- info: 'SteklovLean.FullChartBoundaryTransitionMeasure.integral_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTransitionMeasure.integral_change

end AxiomCheck
