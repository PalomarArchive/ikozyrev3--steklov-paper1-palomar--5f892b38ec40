module

public import SteklovLean.RegularEndAsymptoticHead

@[expose] public section

/-! # Growth estimates from the stated value and derivative expansions
The remainders are retained. In particular the growing radial terms cancel
before estimating the antisymmetric product.
-/
noncomputable section
namespace SteklovLean.RegularEndAsymptoticJetBounds
open EndAsymptoticData RegularEndAsymptoticHead

/-- The three remainder bounds from the differentiated expansion, evaluated
on a value, its radial derivative and its angular derivative. -/
def RemainderBound (c : OneEndData) (E r θ u ur ua : ℝ) : Prop :=
  |u - value c r θ| ≤ E / r ^ 2 ∧ |ur - radial c r θ| ≤ E / r ^ 3 ∧
    |ua - angular c r θ| ≤ E / r ^ 2

private theorem abs_le_add_of_sub_le {x y A B : ℝ} (h : |x - y| ≤ A) (hy : |y| ≤ B) :
    |x| ≤ A + B := by
  have hb := abs_add_le (x - y) y
  rw [sub_add_cancel] at hb
  linarith

/-- All growth bounds needed by the metric error follow from the actual three
remainder estimates, including the cancellation-sensitive radial bounds. -/
theorem jet_bounds (c : OneEndData) {E r θ u ur ua : ℝ} (hE : 0 ≤ E)
    (hr : 1 ≤ r) (hlog : 1 ≤ Real.log r) (h : RemainderBound c E r θ u ur ua) :
    |u| ≤ (coefficientSize c + E) * r ∧
      |ur| ≤ coefficientSize c + E ∧
      |ua| ≤ (coefficientSize c + E) * r ∧
      |u - r * growing c θ| ≤ (coefficientSize c + E) * Real.log r ∧
      |ur - growing c θ| ≤ (coefficientSize c + E) / r := by
  obtain ⟨hg, hv, hrad, hang, hvs, hrs⟩ := head_bounds c hr hlog θ
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hsq : 1 ≤ r ^ 2 := by nlinarith
  have hcube : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
  have h₂ : E / r ^ 2 ≤ E := div_le_self hE hsq
  have h₃ : E / r ^ 3 ≤ E / r := div_le_div_of_nonneg_left hE hr₀ hcube
  have h₃' : E / r ^ 3 ≤ E := h₃.trans (div_le_self hE hr)
  have heR : E ≤ E * r := le_mul_of_one_le_right hE hr
  have heL : E ≤ E * Real.log r := le_mul_of_one_le_right hE hlog
  have hu := abs_le_add_of_sub_le h.1 hv
  have hur := abs_le_add_of_sub_le h.2.1 hrad
  have hua := abs_le_add_of_sub_le h.2.2 hang
  have hus : |u - r * growing c θ| ≤ E / r ^ 2 + coefficientSize c * Real.log r := by
    apply abs_le_add_of_sub_le (y := value c r θ - r * growing c θ) _ hvs
    have he : (u - r * growing c θ) - (value c r θ - r * growing c θ) = u - value c r θ := by ring
    rw [he]
    exact h.1
  have hurs : |ur - growing c θ| ≤ E / r ^ 3 + coefficientSize c / r := by
    apply abs_le_add_of_sub_le (y := radial c r θ - growing c θ) _ hrs
    have he : (ur - growing c θ) - (radial c r θ - growing c θ) = ur - radial c r θ := by ring
    rw [he]
    exact h.2.1
  refine ⟨by nlinarith, by linarith, by nlinarith, by nlinarith, ?_⟩
  rw [add_div]
  linarith

private theorem radial_product_bound {r u ur v vr gu gv Cu Cv : ℝ}
    (hr : 1 ≤ r) (hlog : 1 ≤ Real.log r) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hgu : |gu| ≤ Cu) (hgv : |gv| ≤ Cv) (hur : |ur| ≤ Cu) (hvr : |vr| ≤ Cv)
    (hus : |u - r * gu| ≤ Cu * Real.log r) (hvs : |v - r * gv| ≤ Cv * Real.log r)
    (hut : |ur - gu| ≤ Cu / r) (hvt : |vr - gv| ≤ Cv / r) :
    |v * ur - u * vr| ≤ 4 * Cu * Cv * Real.log r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have he : v * ur - u * vr =
      (v - r * gv) * ur - (u - r * gu) * vr + r * (gv * (ur - gu) - gu * (vr - gv)) := by ring
  rw [he]
  calc
    _ ≤ |v - r * gv| * |ur| + |u - r * gu| * |vr| +
        r * (|gv| * |ur - gu| + |gu| * |vr - gv|) := by
      have h₁ := abs_add_le ((v - r * gv) * ur - (u - r * gu) * vr)
        (r * (gv * (ur - gu) - gu * (vr - gv)))
      have h₂ := abs_sub ((v - r * gv) * ur) ((u - r * gu) * vr)
      have h₃ := abs_sub (gv * (ur - gu)) (gu * (vr - gv))
      simp only [abs_mul, abs_of_pos hr₀] at h₁ h₂ h₃
      nlinarith [mul_le_mul_of_nonneg_left h₃ hr₀.le]
    _ ≤ (Cv * Real.log r) * Cu + (Cu * Real.log r) * Cv +
        r * (Cv * (Cu / r) + Cu * (Cv / r)) := by gcongr
    _ = 2 * Cu * Cv * Real.log r + 2 * Cu * Cv := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hCu hCv)]

/-- Bounds for both antisymmetric products, with every remainder retained. -/
theorem wronskian_bounds (c d : OneEndData) {E F r θ u ur ua v vr va : ℝ}
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hr : 1 ≤ r) (hlog : 1 ≤ Real.log r)
    (hu : RemainderBound c E r θ u ur ua) (hv : RemainderBound d F r θ v vr va) :
    |v * ur - u * vr| ≤ 4 * (coefficientSize c + E) * (coefficientSize d + F) * Real.log r ∧
      |v * ua - u * va| ≤ 2 * (coefficientSize c + E) * (coefficientSize d + F) * r ^ 2 := by
  obtain ⟨huv, hur, hua, hus, hut⟩ := jet_bounds c hE hr hlog hu
  obtain ⟨hvv, hvr, hva, hvs, hvt⟩ := jet_bounds d hF hr hlog hv
  have hC : 0 ≤ coefficientSize c + E := add_nonneg (coefficientSize_nonneg c) hE
  have hD : 0 ≤ coefficientSize d + F := add_nonneg (coefficientSize_nonneg d) hF
  refine ⟨radial_product_bound hr hlog hC hD
    ((head_bounds c hr hlog θ).1.trans (le_add_of_nonneg_right hE))
    ((head_bounds d hr hlog θ).1.trans (le_add_of_nonneg_right hF)) hur hvr hus hvs hut hvt, ?_⟩
  calc
    _ ≤ |v| * |ua| + |u| * |va| := by
      simpa only [abs_mul] using abs_sub (v * ua) (u * va)
    _ ≤ ((coefficientSize d + F) * r) * ((coefficientSize c + E) * r) +
        ((coefficientSize c + E) * r) * ((coefficientSize d + F) * r) := by gcongr
    _ = _ := by ring

/-- The differentiated remainders contribute a vanishing radial integral
error; they are never set equal to zero. -/
theorem radial_remainder_error (c d : OneEndData) {E F r θ u ur ua v vr va : ℝ}
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hr : 1 ≤ r) (hlog : 1 ≤ Real.log r)
    (hu : RemainderBound c E r θ u ur ua) (hv : RemainderBound d F r θ v vr va) :
    |r * (v * ur - u * vr) - r * (value d r θ * radial c r θ - value c r θ * radial d r θ)| ≤
      4 * (coefficientSize c + E) * (coefficientSize d + F) / r := by
  let Cu := coefficientSize c + E
  let Cv := coefficientSize d + F
  have hCu : 0 ≤ Cu := add_nonneg (coefficientSize_nonneg c) hE
  have hCv : 0 ≤ Cv := add_nonneg (coefficientSize_nonneg d) hF
  have hEc : E ≤ Cu := le_add_of_nonneg_left (coefficientSize_nonneg c)
  have hFd : F ≤ Cv := le_add_of_nonneg_left (coefficientSize_nonneg d)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hub := jet_bounds c hE hr hlog hu
  have hvb := jet_bounds d hF hr hlog hv
  have huc : |value c r θ| ≤ Cu * r := (head_bounds c hr hlog θ).2.1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hr₀.le)
  have hvc : |value d r θ| ≤ Cv * r := (head_bounds d hr hlog θ).2.1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF) hr₀.le)
  have h₀u : |u - value c r θ| ≤ Cu / r ^ 2 := hu.1.trans (by gcongr)
  have h₀v : |v - value d r θ| ≤ Cv / r ^ 2 := hv.1.trans (by gcongr)
  have h₁u : |ur - radial c r θ| ≤ Cu / r ^ 3 := hu.2.1.trans (by gcongr)
  have h₁v : |vr - radial d r θ| ≤ Cv / r ^ 3 := hv.2.1.trans (by gcongr)
  have he : r * (v * ur - u * vr) - r * (value d r θ * radial c r θ - value c r θ * radial d r θ) =
      r * ((v - value d r θ) * ur + value d r θ * (ur - radial c r θ) -
        (u - value c r θ) * vr - value c r θ * (vr - radial d r θ)) := by ring
  rw [he, abs_mul, abs_of_pos hr₀]
  calc
    _ ≤ r * (|v - value d r θ| * |ur| + |value d r θ| * |ur - radial c r θ| +
        |u - value c r θ| * |vr| + |value c r θ| * |vr - radial d r θ|) := by
      apply mul_le_mul_of_nonneg_left _ hr₀.le
      have h₁ := abs_sub
        ((v - value d r θ) * ur + value d r θ * (ur - radial c r θ) - (u - value c r θ) * vr)
        (value c r θ * (vr - radial d r θ))
      have h₂ := abs_sub ((v - value d r θ) * ur + value d r θ * (ur - radial c r θ))
        ((u - value c r θ) * vr)
      have h₃ := abs_add_le ((v - value d r θ) * ur) (value d r θ * (ur - radial c r θ))
      simp only [abs_mul] at h₁ h₂ h₃
      linarith
    _ ≤ r * ((Cv / r ^ 2) * Cu + (Cv * r) * (Cu / r ^ 3) +
        (Cu / r ^ 2) * Cv + (Cu * r) * (Cv / r ^ 3)) := by
      have hur : |ur| ≤ Cu := hub.2.1
      have hvr : |vr| ≤ Cv := hvb.2.1
      gcongr
    _ = _ := by dsimp only [Cu, Cv]; field_simp; ring

end SteklovLean.RegularEndAsymptoticJetBounds

/-- info: 'SteklovLean.RegularEndAsymptoticJetBounds.RemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticJetBounds.RemainderBound

/-- info: 'SteklovLean.RegularEndAsymptoticJetBounds.jet_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticJetBounds.jet_bounds

/-- info: 'SteklovLean.RegularEndAsymptoticJetBounds.wronskian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticJetBounds.wronskian_bounds

/-- info: 'SteklovLean.RegularEndAsymptoticJetBounds.radial_remainder_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticJetBounds.radial_remainder_error
