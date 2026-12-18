module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open Set MeasureTheory
namespace SteklovLean.CompactCoverIntegral
variable {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- A finite compact cover bounds the integral of a continuous nonnegative
function by the sum of its integrals on the covering sets, allowing overlaps. -/
theorem integral_le_sum (s : Finset J) (B : J → Set X) (hB : ∀ j, IsCompact (B j))
    (f : X → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    {K : Set X} (hcover : K ⊆ ⋃ j ∈ s, B j) :
    (∫ x in K, f x ∂μ) ≤ ∑ j ∈ s, ∫ x in B j, f x ∂μ := by
  classical
  have hu : IsCompact (⋃ j ∈ s, B j) := s.finite_toSet.isCompact_biUnion (fun j _ ↦ hB j)
  apply (setIntegral_mono_set (hf.continuousOn.integrableOn_compact hu)
    (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall (fun x hx ↦ hcover hx))).trans
  clear hcover K
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    have hu' : IsCompact (⋃ i ∈ s, B i) := s.finite_toSet.isCompact_biUnion (fun i _ ↦ hB i)
    have hi : Integrable f (μ.restrict (B j)) := hf.continuousOn.integrableOn_compact (hB j)
    have hi' : Integrable f (μ.restrict (⋃ i ∈ s, B i)) := hf.continuousOn.integrableOn_compact hu'
    have H := integral_mono_measure (Measure.restrict_union_le (μ := μ) (B j) (⋃ i ∈ s, B i))
      (Filter.Eventually.of_forall hpos) (hi.add_measure hi')
    rw [integral_add_measure hi hi'] at H
    exact H.trans (add_le_add le_rfl (ih hu'))

end SteklovLean.CompactCoverIntegral

/-- info: 'SteklovLean.CompactCoverIntegral.integral_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactCoverIntegral.integral_le_sum
