module

public import SteklovLean.LocalC1ScalarExtension
public import SteklovLean.BoundaryStripPoincare
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
namespace SteklovLean.LocalRectanglePoincare

/-- Poincare on the literal rectangle needs C1 only on a neighbourhood of
that rectangle; both integrals use its actual restricted product volume. -/
theorem integral_sq_le (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : (Icc 0 R).prod (Icc a b) ⊆ U)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (hzero : ∀ t ∈ Icc a b, f (0,t) = 0) :
    (∫ p in (Icc 0 R).prod (Icc a b), (f p)^2) ≤
      4 * R^2 * ∫ p in (Icc 0 R).prod (Icc a b), (fderiv ℝ f p (1,0))^2 := by
  let K := (Icc 0 R).prod (Icc a b)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg, _, heq⟩ := LocalC1ScalarExtension.exists_extension hK hU hKU hf
  have hzero' : ∀ t ∈ Icc a b, g (0,t) = 0 := by
    intro t ht
    exact ((heq (0,t) ⟨⟨le_rfl, hR⟩, ht⟩).eq_of_nhds).trans (hzero t ht)
  have hgder : Continuous (fun p ↦ fderiv ℝ g p (1,0)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hiter (v : ℝ × ℝ → ℝ) (hv : Continuous v) :
      (∫ p in K, v p) = ∫ t in a..b, ∫ x in 0..R, v (x,t) := by
    have hmeasure : (volume.restrict (Icc (0 : ℝ) R)).prod
        (volume.restrict (Icc a b)) = (volume : Measure (ℝ × ℝ)).restrict K := by
      rw [Measure.prod_restrict]
      rfl
    have hi : IntegrableOn v K volume := hv.continuousOn.integrableOn_compact hK
    change Integrable v (volume.restrict K) at hi
    rw [← hmeasure] at hi
    rw [← hmeasure, integral_prod_symm _ hi]
    simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc]
  have H := BoundaryStripPoincare.integral_sq_le R a b hR hab g hg hzero'
  rw [← hiter (fun p ↦ (g p)^2) (hg.continuous.pow 2),
    ← hiter (fun p ↦ (fderiv ℝ g p (1,0))^2) (hgder.pow 2)] at H
  have hv : (∫ p in K, (g p)^2) = ∫ p in K, (f p)^2 :=
    setIntegral_congr_fun hK.measurableSet (fun p hp ↦ congrArg (fun z : ℝ ↦ z^2) (heq p hp).eq_of_nhds)
  have hd : (∫ p in K, (fderiv ℝ g p (1,0))^2) =
      ∫ p in K, (fderiv ℝ f p (1,0))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro p hp
    change (fderiv ℝ g p (1,0))^2 = (fderiv ℝ f p (1,0))^2
    rw [(heq p hp).fderiv_eq]
  rw [hv, hd] at H
  exact H

end SteklovLean.LocalRectanglePoincare

/-- info: 'SteklovLean.LocalRectanglePoincare.integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalRectanglePoincare.integral_sq_le
