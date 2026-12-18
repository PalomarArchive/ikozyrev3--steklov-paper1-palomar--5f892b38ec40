module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.TranslatedRectangleIntegral

/-- Translation preserves the actual restricted volume on the exact image,
so the integral identity holds without a hidden Jacobian or domain enlargement. -/
theorem integral_translate (p : ℝ × ℝ) (K : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (∫ z in (fun z ↦ p+z) '' K, f z) = ∫ z in K, f (p+z) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddLeftInvariant)
  let T := Homeomorph.addLeft p
  have hm : Measure.map T volume = (volume : Measure (ℝ × ℝ)) :=
    map_add_left_eq_self volume p
  have h := T.measurableEmbedding.restrict_map volume (T '' K)
  rw [hm, preimage_image_eq _ T.injective] at h
  change (∫ z in T '' K, f z) = _
  rw [h, T.measurableEmbedding.integral_map]
  rfl

/-- Fubini on an actual compact rectangle needs only continuity there. -/
theorem integral_rectangle (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ((Icc a b).prod (Icc c d))) :
    (∫ z in (Icc a b).prod (Icc c d), f z) =
      ∫ t in c..d, ∫ x in a..b, f (x,t) := by
  have hm : (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) =
      (volume : Measure (ℝ × ℝ)).restrict ((Icc a b).prod (Icc c d)) := by
    rw [Measure.prod_restrict]
    rfl
  have hi : IntegrableOn f ((Icc a b).prod (Icc c d)) volume :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change Integrable f (volume.restrict ((Icc a b).prod (Icc c d))) at hi
  rw [← hm] at hi
  rw [← hm, integral_prod_symm _ hi]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]

/-- The same compact integral with the iterated order reversed. -/
theorem integral_rectangle_swap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ((Icc a b).prod (Icc c d))) :
    (∫ z in (Icc a b).prod (Icc c d), f z) =
      ∫ x in a..b, ∫ t in c..d, f (x,t) := by
  have hm : (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) =
      (volume : Measure (ℝ × ℝ)).restrict ((Icc a b).prod (Icc c d)) := by
    rw [Measure.prod_restrict]
    rfl
  have hi : IntegrableOn f ((Icc a b).prod (Icc c d)) volume :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change Integrable f (volume.restrict ((Icc a b).prod (Icc c d))) at hi
  rw [← hm] at hi
  rw [← hm, integral_prod _ hi]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]

/-- A translated rectangle is integrated with its actual image and standard
volume; only local continuity of the original integrand is required. -/
theorem integral_translated_rectangle (p : ℝ × ℝ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f ((fun z ↦ p+z) '' ((Icc a b).prod (Icc c d)))) :
    (∫ z in (fun z ↦ p+z) '' ((Icc a b).prod (Icc c d)), f z) =
      ∫ t in c..d, ∫ x in a..b, f (p+(x,t)) := by
  rw [integral_translate]
  exact integral_rectangle a b c d hab hcd _
    (hf.comp (continuous_const.add continuous_id).continuousOn (mapsTo_image _ _))

end SteklovLean.TranslatedRectangleIntegral

/-- info: 'SteklovLean.TranslatedRectangleIntegral.integral_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TranslatedRectangleIntegral.integral_translate

/-- info: 'SteklovLean.TranslatedRectangleIntegral.integral_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TranslatedRectangleIntegral.integral_rectangle

/-- info: 'SteklovLean.TranslatedRectangleIntegral.integral_rectangle_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TranslatedRectangleIntegral.integral_rectangle_swap

/-- info: 'SteklovLean.TranslatedRectangleIntegral.integral_translated_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TranslatedRectangleIntegral.integral_translated_rectangle
