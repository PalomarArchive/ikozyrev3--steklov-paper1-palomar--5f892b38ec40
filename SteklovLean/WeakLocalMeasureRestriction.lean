module

public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Removing an auxiliary measure restriction on a contained weak domain

All tests and compact L² sets stay within the restriction set. Their integrals
therefore use the original measure literally. The test domain is unchanged.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace SteklovLean.WeakLocalMeasureRestriction

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- On a contained domain, the restricted-measure weak identity is the
same identity for the original measure. -/
theorem weakLine {f g : E → ℝ} {v : E} {U S : Set E}
    (hS : MeasurableSet S) (hUS : U ⊆ S)
    (H : HasWeakLineDerivAtOn (μ.restrict S) f g v U) :
    HasWeakLineDerivAtOn μ f g v U := by
  intro φ hφ hφc hφU
  have h := H φ hφ hφc hφU
  rw [integral_restrict_eq_integral_of_tsupport_subset hS
      (tsupport_mul_subset_right.trans
        ((EuclideanClosable.tsupport_fderiv_apply_subset v).trans (hφU.trans hUS))),
    integral_restrict_eq_integral_of_tsupport_subset hS
      (tsupport_mul_subset_right.trans (hφU.trans hUS))] at h
  exact h

/-- Both ordered weak derivatives and every compact L² slot retain the
same original measure after removing the redundant restriction. -/
theorem weakSecond {f g h : E → ℝ} {v w : E} {U S : Set E}
    (hS : MeasurableSet S) (hUS : U ⊆ S)
    (H : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict S) f g h v w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U := by
  refine ⟨⟨weakLine hS hUS H.1.1, weakLine hS hUS H.1.2⟩, ?_⟩
  intro K hK hKU
  have h := H.2 K hK hKU
  rwa [Measure.restrict_restrict_of_subset (hKU.trans hUS)] at h

/-- Fixed weak readings on every compact piece give the same readings on
the entire test domain. The test's own compact support supplies its witness. -/
theorem weakSecond_of_compacts {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : ∀ K : Set E, IsCompact K → K ⊆ U →
      HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w K) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro φ hφ hφc hφU
    exact (H (tsupport φ) hφc hφU).1.1 φ hφ hφc Subset.rfl
  · intro φ hφ hφc hφU
    exact (H (tsupport φ) hφc hφU).1.2 φ hφ hφc Subset.rfl
  · intro K hK hKU
    exact (H K hK hKU).2 K hK Subset.rfl

end SteklovLean.WeakLocalMeasureRestriction

/-- info: 'SteklovLean.WeakLocalMeasureRestriction.weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMeasureRestriction.weakLine

/-- info: 'SteklovLean.WeakLocalMeasureRestriction.weakSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMeasureRestriction.weakSecond

/-- info: 'SteklovLean.WeakLocalMeasureRestriction.weakSecond_of_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLocalMeasureRestriction.weakSecond_of_compacts
