module

public import SteklovLean.RectangleOverlapPoincare
public import SteklovLean.LocalC1ScalarExtension

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace SteklovLean.LocalRectangleOverlapPoincare

private theorem iter_congr (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (v w : ℝ × ℝ → ℝ)
    (h : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, v (x,t) = w (x,t)) :
    (∫ t in c..d, ∫ x in a..b, v (x,t)) = ∫ t in c..d, ∫ x in a..b, w (x,t) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcd] at ht
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact h x hx t ht

/-- The overlap estimate requires C1 only near the actual large rectangle.
All four scalar and derivative integrals retain their original local values. -/
theorem mass_le (R S a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ S)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hKU : (Icc 0 R).prod (Icc 0 S) ⊆ U)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    (∫ t in 0..S, ∫ x in 0..R, (f (x,t))^2) ≤
      8*R^2 * (∫ t in 0..S, ∫ x in 0..R, (fderiv ℝ f (x,t) (1,0))^2) +
      (2*R/(b-a)) *
        (8*S^2 * (∫ x in a..b, ∫ t in 0..S, (fderiv ℝ f (x,t) (0,1))^2) +
          (2*S/(d-c)) * ∫ x in a..b, ∫ t in c..d, (f (x,t))^2) := by
  let K := (Icc 0 R).prod (Icc 0 S)
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  have hS : 0 ≤ S := le_trans hc (le_trans hcd.le hd)
  obtain ⟨g, hg, _, heq⟩ := LocalC1ScalarExtension.exists_extension
    (isCompact_Icc.prod isCompact_Icc) hU hKU hf
  have hv (z : ℝ × ℝ) (hz : z ∈ K) : (g z)^2 = (f z)^2 :=
    congrArg (fun t : ℝ ↦ t^2) (heq z hz).eq_of_nhds
  have he (z : ℝ × ℝ) (hz : z ∈ K) (v : ℝ × ℝ) :
      (fderiv ℝ g z v)^2 = (fderiv ℝ f z v)^2 := by rw [(heq z hz).fderiv_eq]
  have h1 := iter_congr 0 R 0 S hR hS (fun z ↦ (g z)^2) (fun z ↦ (f z)^2)
    (fun x hx t ht ↦ hv (x,t) ⟨hx,ht⟩)
  have h2 := iter_congr 0 R 0 S hR hS
    (fun z ↦ (fderiv ℝ g z (1,0))^2) (fun z ↦ (fderiv ℝ f z (1,0))^2)
    (fun x hx t ht ↦ he (x,t) ⟨hx,ht⟩ (1,0))
  have h3 := iter_congr 0 S a b hS hab.le
    (fun z ↦ (fderiv ℝ g (z.2,z.1) (0,1))^2) (fun z ↦ (fderiv ℝ f (z.2,z.1) (0,1))^2)
    (fun t ht x hx ↦ he (x,t) ⟨⟨le_trans ha hx.1, le_trans hx.2 hb⟩,ht⟩ (0,1))
  have h4 := iter_congr c d a b hcd.le hab.le
    (fun z ↦ (g (z.2,z.1))^2) (fun z ↦ (f (z.2,z.1))^2)
    (fun t ht x hx ↦ hv (x,t)
      ⟨⟨le_trans ha hx.1, le_trans hx.2 hb⟩, ⟨le_trans hc ht.1, le_trans ht.2 hd⟩⟩)
  have H := RectangleOverlapPoincare.mass_le R S a b c d ha hab hb hc hcd hd g hg
  rw [h1, h2, h3, h4] at H
  exact H

/-- The same local estimate on a translated rectangle retains the true
ambient derivatives of the original scalar, so it can lie inside an interior chart. -/
theorem translated_mass_le (p : ℝ × ℝ) (R S a b c d : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ S)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : ∀ z ∈ (Icc 0 R).prod (Icc 0 S), p + z ∈ U)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    (∫ t in 0..S, ∫ x in 0..R, (f (p+(x,t)))^2) ≤
      8*R^2 * (∫ t in 0..S, ∫ x in 0..R, (fderiv ℝ f (p+(x,t)) (1,0))^2) +
      (2*R/(b-a)) *
        (8*S^2 * (∫ x in a..b, ∫ t in 0..S, (fderiv ℝ f (p+(x,t)) (0,1))^2) +
          (2*S/(d-c)) * ∫ x in a..b, ∫ t in c..d, (f (p+(x,t)))^2) := by
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  have hS : 0 ≤ S := le_trans hc (le_trans hcd.le hd)
  let V := (fun z : ℝ × ℝ ↦ p+z) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ 1 (fun z ↦ f (p+z)) V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz ↦ hz)
  have hder (z : ℝ × ℝ) (hz : z ∈ (Icc 0 R).prod (Icc 0 S)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ f (p+w)) z v = fderiv ℝ f (p+z) v := by
    have hs : HasFDerivAt (fun w : ℝ × ℝ ↦ p+w)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
      exact (hasFDerivAt_id z).const_add p
    have ht := ((hf.contDiffAt (hU.mem_nhds (hKU z hz))).differentiableAt one_ne_zero).hasFDerivAt.comp z hs
    change fderiv ℝ (f ∘ (fun w : ℝ × ℝ ↦ p+w)) z v = _
    rw [ht.fderiv]
    rfl
  have h2 := iter_congr 0 R 0 S hR hS
    (fun z ↦ (fderiv ℝ (fun w ↦ f (p+w)) z (1,0))^2)
    (fun z ↦ (fderiv ℝ f (p+z) (1,0))^2)
    (fun x hx t ht ↦ congrArg (fun r : ℝ ↦ r^2) (hder (x,t) ⟨hx,ht⟩ (1,0)))
  have h3 := iter_congr 0 S a b hS hab.le
    (fun z ↦ (fderiv ℝ (fun w ↦ f (p+w)) (z.2,z.1) (0,1))^2)
    (fun z ↦ (fderiv ℝ f (p+(z.2,z.1)) (0,1))^2)
    (fun t ht x hx ↦ congrArg (fun r : ℝ ↦ r^2)
      (hder (x,t) ⟨⟨le_trans ha hx.1, le_trans hx.2 hb⟩,ht⟩ (0,1)))
  have H := mass_le R S a b c d ha hab hb hc hcd hd hV hKU (fun z ↦ f (p+z)) hg
  rw [h2, h3] at H
  exact H

end SteklovLean.LocalRectangleOverlapPoincare

/-- info: 'SteklovLean.LocalRectangleOverlapPoincare.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalRectangleOverlapPoincare.mass_le

/-- info: 'SteklovLean.LocalRectangleOverlapPoincare.translated_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalRectangleOverlapPoincare.translated_mass_le
