module

public import SteklovLean.TranslatedRectangleIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.RectangleIntegralBounds

/-- Pointwise comparison on the compact rectangle suffices; neither integrand
needs a continuous extension outside the rectangle. -/
theorem mono (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Icc a b).prod (Icc c d)))
    (hg : ContinuousOn g ((Icc a b).prod (Icc c d)))
    (hfg : ∀ z ∈ (Icc a b).prod (Icc c d), f z ≤ g z) :
    (∫ t in c..d, ∫ x in a..b, f (x,t)) ≤
      ∫ t in c..d, ∫ x in a..b, g (x,t) := by
  rw [← TranslatedRectangleIntegral.integral_rectangle a b c d hab hcd f hf,
    ← TranslatedRectangleIntegral.integral_rectangle a b c d hab hcd g hg]
  exact setIntegral_mono_on
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (isClosed_Icc.prod isClosed_Icc).measurableSet hfg

/-- The same comparison in the other iterated order, needed on the anchor
rectangle in the overlap estimate. -/
theorem mono_swap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Icc a b).prod (Icc c d)))
    (hg : ContinuousOn g ((Icc a b).prod (Icc c d)))
    (hfg : ∀ z ∈ (Icc a b).prod (Icc c d), f z ≤ g z) :
    (∫ x in a..b, ∫ t in c..d, f (x,t)) ≤
      ∫ x in a..b, ∫ t in c..d, g (x,t) := by
  rw [← TranslatedRectangleIntegral.integral_rectangle_swap a b c d hab hcd f hf,
    ← TranslatedRectangleIntegral.integral_rectangle_swap a b c d hab hcd g hg]
  exact setIntegral_mono_on
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (isClosed_Icc.prod isClosed_Icc).measurableSet hfg

/-- Nonnegative energy on the intermediate strip is bounded by energy on the
whole rectangle. The two sides have the orders used by overlap Poincare. -/
theorem strip_le (R S a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ R) (hS : 0 ≤ S) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((Icc 0 R).prod (Icc 0 S)))
    (hpos : ∀ z ∈ (Icc 0 R).prod (Icc 0 S), 0 ≤ f z) :
    (∫ x in a..b, ∫ t in 0..S, f (x,t)) ≤
      ∫ t in 0..S, ∫ x in 0..R, f (x,t) := by
  have hsub : (Icc a b).prod (Icc 0 S) ⊆ (Icc 0 R).prod (Icc 0 S) := by
    intro z hz
    exact ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, hz.2⟩
  rw [← TranslatedRectangleIntegral.integral_rectangle_swap a b 0 S hab hS f
    (hf.mono hsub), ← TranslatedRectangleIntegral.integral_rectangle 0 R 0 S
    (ha.trans (hab.trans hb)) hS f hf]
  exact setIntegral_mono_set (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    ((ae_restrict_iff' (isClosed_Icc.prod isClosed_Icc).measurableSet).2
      (Filter.Eventually.of_forall (fun z hz ↦ hpos z hz)))
    (Filter.Eventually.of_forall (fun z hz ↦ hsub hz))

end SteklovLean.RectangleIntegralBounds

/-- info: 'SteklovLean.RectangleIntegralBounds.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RectangleIntegralBounds.mono

/-- info: 'SteklovLean.RectangleIntegralBounds.mono_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RectangleIntegralBounds.mono_swap

/-- info: 'SteklovLean.RectangleIntegralBounds.strip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RectangleIntegralBounds.strip_le
