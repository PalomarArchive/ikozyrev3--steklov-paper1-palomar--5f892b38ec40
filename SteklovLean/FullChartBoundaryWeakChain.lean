module

public import SteklovLean.BoundaryWeakParameter
public import SteklovLean.WeakLineDiffeomorphism
public import SteklovLean.FullChartBoundaryHalfEnergyPullback
public import SteklovLean.WeakDerivChangeOfVariables

@[expose] public section

/-!
# The weak chain rule for the actual physical boundary transition

The original B32 field and its installed tangentialDerivative are read
through the actual chart transition. Compact-local L² bounds come from the
geometric measure comparison. Smooth localization gives a global weak
line derivative with both the cutoff and transition derivative terms.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryWeakChain

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryTangentialDerivative
open BoundaryInverseParameter BoundaryWeakParameter WeakDeriv
open FullChartBoundaryTransition FullChartBoundaryTransitionBounds FullChartBoundaryHalfEnergyPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hw in
/-- Actual nonlinear chart composition preserves the local weak L²
derivative, with its signed chain factor and its honest test domain. -/
theorem weakLine_comp_locallyL2 {f g : ℝ → ℝ} {W : Set ℝ}
    (h : HasWeakLineDerivAtOnLocallyL2 volume f g 1 W) :
    HasWeakLineDerivAtOnLocallyL2 volume (f ∘ transition e z w c d)
      (fun t ↦ deriv (transition e z w c d) t * g (transition e z w c d t)) 1
      (overlap e z c d ∩ (transition e z w c d) ⁻¹' W) := by
  refine ⟨?_, fun K hK hKU ↦ ?_⟩
  · exact WeakLineDiffeomorphism.weakLine_comp (transitionHomeomorph e z w c d hz hw)
      (fun _ ht ↦ contDiffAt_transition e z w c d hz ht)
      (fun _ ht ↦ contDiffAt_transition e w z d c hw ht) h.1
  · have hKS : K ⊆ overlap e z c d := fun t ht ↦ (hKU ht).1
    have hI := isCompact_transition_image e z w c d hz hK hKS
    have hIW : transition e z w c d '' K ⊆ W := by
      rintro y ⟨t, ht, rfl⟩
      exact (hKU ht).2
    obtain ⟨hf, hg⟩ := h.2 _ hI hIW
    obtain ⟨B, _, hB⟩ := exists_map_bound_on_image e z w c d hz hw hK hKS
    have hm : AEMeasurable (transition e z w c d) (volume.restrict K) :=
      (show ContinuousOn (transition e z w c d) K from fun t ht ↦
        (contDiffAt_transition e z w c d hz (hKS ht)).continuousAt.continuousWithinAt).aemeasurable
        hK.measurableSet
    have hfK := (hf.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map hm
    have hgK := (hg.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map hm
    have hdc : ContinuousOn (deriv (transition e z w c d)) K := fun t ht ↦
      (contDiffAt_deriv_transition e z w c d hz (hKS ht)).continuousAt.continuousWithinAt
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hdc
    have hd : MemLp (deriv (transition e z w c d)) (⊤ : ℝ≥0∞) (volume.restrict K) :=
      memLp_top_of_bound (hdc.aestronglyMeasurable hK.measurableSet) A
        ((ae_restrict_mem hK.measurableSet).mono fun t ht ↦ hA t ht)
    exact ⟨hfK, hd.fun_mul (r := 2) hgK⟩

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The original value field read through the actual boundary transition. -/
def valueLine (scale : ℝ) (f : B32 Unit) (t : ℝ) : ℝ :=
  (i12 (j32 f) ()) (angleParameter scale (transition e z w c d t))

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The original tangential derivative field, including its inverse source
scale, read through the same actual boundary transition. -/
def tangentLine (scale : ℝ) (f : B32 Unit) (t : ℝ) : ℝ :=
  (i12 (tangentialDerivative scale f) ()) (angleParameter scale (transition e z w c d t))

include hz hw in
/-- The source B32 field has the genuine physical weak chain derivative.
No weak-compatibility premise is supplied for the transported field. -/
theorem b32_weakLine (f : B32 Unit) {scale : ℝ} (hs : 0 < scale) :
    HasWeakLineDerivAtOnLocallyL2 volume (valueLine e z w c d scale f)
      (fun t ↦ deriv (transition e z w c d) t * tangentLine e z w c d scale f t) 1
      (overlap e z c d ∩ (transition e z w c d) ⁻¹'
        Ioo (-scale * Real.pi) (scale * Real.pi)) :=
  weakLine_comp_locallyL2 e z w c d hz hw (b32_tangential_weakLine f () hs)

include hz hw in
/-- Smooth localization gives globally L² value and derivative fields and
a global weak line identity. Both derivative terms are derived, with the
source scale already contained in the installed tangentialDerivative. -/
theorem b32_localized_weak_global (f : B32 Unit) {scale : ℝ} (hs : 0 < scale)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ overlap e z c d ∩ (transition e z w c d) ⁻¹'
      Ioo (-scale * Real.pi) (scale * Real.pi)) :
    let u : ℝ → ℝ := fun t ↦ χ t * valueLine e z w c d scale f t
    let v : ℝ → ℝ := fun t ↦ deriv χ t * valueLine e z w c d scale f t +
      χ t * deriv (transition e z w c d) t * tangentLine e z w c d scale f t
    MemLp u 2 volume ∧ MemLp v 2 volume ∧ HasWeakLineDerivAt volume u v 1 ∧
      tsupport u ∪ tsupport v ⊆ tsupport χ := by
  dsimp only
  let U := overlap e z c d ∩ (transition e z w c d) ⁻¹' Ioo (-scale * Real.pi) (scale * Real.pi)
  let u : ℝ → ℝ := fun t ↦ χ t * valueLine e z w c d scale f t
  let v : ℝ → ℝ := fun t ↦ deriv χ t * valueLine e z w c d scale f t +
    χ t * deriv (transition e z w c d) t * tangentLine e z w c d scale f t
  have H : HasWeakLineDerivAtOnLocallyL2 volume u v 1 U := by
    have H := (b32_weakLine e z w c d hz hw f hs).mul_smooth_locallyL2 hχ
    apply H.congr_on (fun _ _ ↦ rfl)
    intro t _
    dsimp only [v]
    rw [fderiv_apply_one_eq_deriv]
    ring
  have hzero (t : ℝ) (ht : t ∉ tsupport χ) : u t = 0 ∧ v t = 0 := by
    simp only [u, v, image_eq_zero_of_notMem_tsupport ht, deriv_of_notMem_tsupport ht,
      zero_mul, add_zero, and_self]
  have huS : tsupport u ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).1)
  have hvS : tsupport v ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).2)
  have hmem (q : ℝ → ℝ) (hqS : tsupport q ⊆ tsupport χ)
      (hq : MemLp q 2 (volume.restrict (tsupport χ))) : MemLp q 2 volume := by
    have hi := (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet).mpr hq
    apply hi.ae_eq
    filter_upwards [] with t
    by_cases ht : t ∈ tsupport χ
    · exact indicator_of_mem ht q
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hqS H))]
  have hU : IsOpen U := (transitionHomeomorph e z w c d hz hw).isOpen_inter_preimage isOpen_Ioo
  have hglob := WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp hU
    (huS.trans hχU) (hvS.trans hχU)
    (hχc.of_isClosed_subset ((isClosed_tsupport u).union (isClosed_tsupport v))
      (union_subset huS hvS)) H.1
  exact ⟨hmem u huS (H.2 _ hχc hχU).1, hmem v hvS (H.2 _ hχc hχU).2,
    hglob, union_subset huS hvS⟩

end SteklovLean.FullChartBoundaryWeakChain

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryWeakChain.weakLine_comp_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryWeakChain.weakLine_comp_locallyL2

/-- info: 'SteklovLean.FullChartBoundaryWeakChain.valueLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryWeakChain.valueLine

/-- info: 'SteklovLean.FullChartBoundaryWeakChain.tangentLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryWeakChain.tangentLine

/-- info: 'SteklovLean.FullChartBoundaryWeakChain.b32_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryWeakChain.b32_weakLine

/-- info: 'SteklovLean.FullChartBoundaryWeakChain.b32_localized_weak_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryWeakChain.b32_localized_weak_global

end AxiomCheck
