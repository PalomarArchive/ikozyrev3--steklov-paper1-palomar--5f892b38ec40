module

public import SteklovLean.BoundaryLineHalfEnergyLocalization
public import SteklovLean.BoundaryLinePeriodization
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Half-order energy through the actual boundary periodization

The quotient metric uses the shorter of the two circle arcs. A positive
support margin controls pairs across the cut; those pairs are not omitted
from the double integral.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryHalfEnergyPeriodization

open BoundaryLinePeriodization BoundaryLineHalfEnergy BoundaryLineHalfEnergyLocalization
open BoundaryRealL2

private theorem ordered_dist_coe {T : ℝ} (hT : 0 < T) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    dist (x : AddCircle T) (y : AddCircle T) = min (y - x) (T - (y - x)) := by
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hdT : y - x ≤ T := by linarith
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  by_cases hh : y - x ≤ T / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff T hT.ne').mpr
      (by rwa [abs_of_nonneg hd, abs_of_pos hT]), abs_of_nonneg hd,
      min_eq_left (by linarith)]
  · have he : ((y - x - T : ℝ) : AddCircle T) = ((y - x : ℝ) : AddCircle T) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← he, (AddCircle.norm_coe_eq_abs_iff T hT.ne').mpr
      (by rw [abs_of_nonpos (by linarith), abs_of_pos hT]; linarith),
      abs_of_nonpos (by linarith : y - x - T ≤ 0), min_eq_right (by linarith)]
    ring

private theorem dist_coe_eq_min {T : ℝ} (hT : 0 < T) {x y : ℝ}
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    dist (x : AddCircle T) (y : AddCircle T) = min (dist x y) (T - dist x y) := by
  rcases le_total x y with hxy | hyx
  · rw [ordered_dist_coe hT hx.1 hxy hy.2]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [dist_comm (x : AddCircle T), ordered_dist_coe hT hy.1 hyx hx.2]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]

private theorem angular_kernel_le {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (f : ℝ → ℝ) (hzero : ∀ x ∈ Icc 0 T, x ∉ Icc δ (T - δ) → f x = 0)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    ‖f x - f y‖ ^ 2 / dist (x : AddCircle T) (y : AddCircle T) ^ 2 ≤
      kernel f (x, y) + (2 / δ ^ 2) * (‖f x‖ ^ 2 + ‖f y‖ ^ 2) := by
  by_cases hh : dist x y ≤ T / 2
  · rw [dist_coe_eq_min hT hx hy, min_eq_left (by linarith)]
    exact le_add_of_nonneg_right (by positivity)
  have hdist : dist (x : AddCircle T) (y : AddCircle T) = T - dist x y := by
    rw [dist_coe_eq_min hT hx hy, min_eq_right (by linarith)]
  have hcentral (hc : x ∈ Icc δ (T - δ) ∨ y ∈ Icc δ (T - δ)) :
      δ ≤ dist (x : AddCircle T) (y : AddCircle T) := by
    rw [hdist, Real.dist_eq]
    have hdiff : |x - y| ≤ T - δ := by
      rw [abs_le]
      rcases hc with hc | hc <;> constructor <;> linarith [hc.1, hc.2, hx.1, hx.2, hy.1, hy.2]
    linarith
  by_cases hz : f x = 0 ∧ f y = 0
  · rw [hz.1, hz.2, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact add_nonneg (kernel_nonneg f (x, y)) (by positivity)
  have hc : x ∈ Icc δ (T - δ) ∨ y ∈ Icc δ (T - δ) := by
    by_contra h
    have H := not_or.mp h
    exact hz ⟨hzero x hx H.1, hzero y hy H.2⟩
  have hd := hcentral hc
  have hd2 : δ ^ 2 ≤ dist (x : AddCircle T) (y : AddCircle T) ^ 2 :=
    pow_le_pow_left₀ hδ.le hd 2
  have hn : ‖f x - f y‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖f y‖ ^ 2) := by
    have H := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f x) (f y)) 2
    nlinarith [sq_nonneg (‖f x‖ - ‖f y‖)]
  calc
    _ ≤ ‖f x - f y‖ ^ 2 / δ ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ) hd2
    _ ≤ (2 * (‖f x‖ ^ 2 + ‖f y‖ ^ 2)) / δ ^ 2 := div_le_div_of_nonneg_right hn (sq_nonneg _)
    _ = (2 / δ ^ 2) * (‖f x‖ ^ 2 + ‖f y‖ ^ 2) := by ring
    _ ≤ _ := le_add_of_nonneg_left (kernel_nonneg f (x, y))

/-- The genuine difference kernel of a real field on the boundary circle. -/
def circleKernel (g : AddCircle (2 * Real.pi) → ℝ)
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  ‖g p.1 - g p.2‖ ^ 2 / dist p.1 p.2 ^ 2

theorem circleKernel_nonneg (g : AddCircle (2 * Real.pi) → ℝ)
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : 0 ≤ circleKernel g p := by
  unfold circleKernel
  positivity

theorem measurable_circleKernel {g : AddCircle (2 * Real.pi) → ℝ} (hg : Measurable g) :
    Measurable (circleKernel g) :=
  (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).norm.pow_const 2).div
    ((measurable_fst.dist measurable_snd).pow_const 2)

/-- Nonnegative circle energy with the actual normalized Haar measure. -/
def circleEnergy (g : AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (circleKernel g p) ∂CircleMeasure.prod CircleMeasure

/-- The actual real parameter always lies in its closed fundamental window. -/
theorem parameter_mem_window {scale : ℝ} (hscale : 0 < scale)
    (θ : AddCircle (2 * Real.pi)) :
    parameter scale θ ∈ Icc (-scale * Real.pi) (scale * Real.pi) := by
  have hx := (AddCircle.equivIoc (2 * Real.pi) 0 θ).property
  dsimp only [parameter, angle]
  constructor <;> nlinarith [mul_pos hscale hx.1, mul_le_mul_of_nonneg_left hx.2 hscale.le]

/-- Pointwise comparison keeps both arcs. The support margin δ is measured
in the same angular coordinate as the actual periodization. -/
theorem kernel_periodize_le {scale δ : ℝ} (hscale : 0 < scale) (hδ : 0 < δ)
    (f : ℝ → ℝ)
    (hzero : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), t ∉ Icc δ (2 * Real.pi - δ) →
      f (scale * (t - Real.pi)) = 0)
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    circleKernel (f ∘ parameter scale) p ≤
      scale ^ 2 * kernel f (parameter scale p.1, parameter scale p.2) +
        (2 / δ ^ 2) * (‖f (parameter scale p.1)‖ ^ 2 + ‖f (parameter scale p.2)‖ ^ 2) := by
  have hx : angle p.1 ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨(AddCircle.equivIoc (2 * Real.pi) 0 p.1).property.1.le,
      by simpa only [angle, zero_add] using (AddCircle.equivIoc (2 * Real.pi) 0 p.1).property.2⟩
  have hy : angle p.2 ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨(AddCircle.equivIoc (2 * Real.pi) 0 p.2).property.1.le,
      by simpa only [angle, zero_add] using (AddCircle.equivIoc (2 * Real.pi) 0 p.2).property.2⟩
  have H := angular_kernel_le (by positivity : 0 < 2 * Real.pi) hδ
    (fun t ↦ f (scale * (t - Real.pi))) hzero hx hy
  have hθ : ((angle p.1 : ℝ) : AddCircle (2 * Real.pi)) = p.1 := AddCircle.coe_equivIoc
  have hφ : ((angle p.2 : ℝ) : AddCircle (2 * Real.pi)) = p.2 := AddCircle.coe_equivIoc
  rw [hθ, hφ] at H
  have ha : LipschitzWith ‖scale‖₊ (fun t : ℝ ↦ scale * (t - Real.pi)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
    rw [show scale * (x - Real.pi) - scale * (y - Real.pi) = scale * (x - y) by ring, abs_mul]
  have HK := kernel_comp_le (K := univ) ha.lipschitzOnWith f (mem_univ (angle p.1)) (mem_univ (angle p.2))
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hscale] at HK
  exact H.trans (add_le_add HK le_rfl)

/-- The known affine/Haar measure bound retains the actual parameter window. -/
theorem map_parameter_le_window {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (parameter scale) CircleMeasure ≤
      ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) •
        volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi)) := by
  have hmem : ∀ᵐ x ∂Measure.map (parameter scale) CircleMeasure,
      x ∈ Icc (-scale * Real.pi) (scale * Real.pi) := by
    apply (ae_map_iff (parameter_measurable scale).aemeasurable measurableSet_Icc).mpr
    exact ae_of_all _ (parameter_mem_window hscale)
  calc
    _ = (Measure.map (parameter scale) CircleMeasure).restrict
        (Icc (-scale * Real.pi) (scale * Real.pi)) := (Measure.restrict_eq_self_of_ae_mem hmem).symm
    _ ≤ (ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) • (volume : Measure ℝ)).restrict
        (Icc (-scale * Real.pi) (scale * Real.pi)) :=
      Measure.restrict_mono subset_rfl (map_parameter_le hscale)
    _ = _ := Measure.restrict_smul _ _ _

/-- Nonnegative integration through the actual parameter with its exact
normalized-Haar factor and a restricted real target window. -/
theorem lintegral_parameter_le_window {scale : ℝ} (hscale : 0 < scale)
    {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ θ, q (parameter scale θ) ∂CircleMeasure) ≤
      ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) *
        ∫⁻ t, q t ∂volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi)) := by
  calc
    _ = ∫⁻ t, q t ∂Measure.map (parameter scale) CircleMeasure :=
      (lintegral_map hq (parameter_measurable scale)).symm
    _ ≤ ∫⁻ t, q t ∂(ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) •
        volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) :=
      lintegral_mono' (map_parameter_le_window hscale) le_rfl
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul]

/-- The normalized circle energy of the actual periodization is bounded by
line-window energy and an L² error from pairs crossing the cut. The exact
affine/Haar factors remain visible; no output integrability is assumed. -/
theorem circleEnergy_periodize_le {scale δ : ℝ} (hscale : 0 < scale) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hzero : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), t ∉ Icc δ (2 * Real.pi - δ) →
      f (scale * (t - Real.pi)) = 0) :
    circleEnergy (f ∘ parameter scale) ≤
      ENNReal.ofReal (scale ^ 2) *
          (ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) * ENNReal.ofReal ((2 * Real.pi * scale)⁻¹)) *
        energy (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) f +
      ENNReal.ofReal (2 / δ ^ 2) *
        (ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) *
            squareIntegral (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) f +
          ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) *
            squareIntegral (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) f) := by
  let ν : Measure ℝ := volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * scale)⁻¹)
  let q : AddCircle (2 * Real.pi) → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal (‖f (parameter scale θ)‖ ^ 2)
  let k : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (kernel f p)
  let kp := fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
    k (parameter scale p.1, parameter scale p.2)
  have hk : Measurable k := ENNReal.measurable_ofReal.comp (measurable_kernel hf)
  have hkp : Measurable kp := hk.comp ((parameter_measurable scale).prodMap (parameter_measurable scale))
  have hq : Measurable q :=
    ENNReal.measurable_ofReal.comp ((hf.comp (parameter_measurable scale)).norm.pow_const 2)
  have hckp : Measurable (fun p ↦ ENNReal.ofReal (scale ^ 2) * kp p) := measurable_const.mul hkp
  have hqf : Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ q p.1) :=
    hq.comp measurable_fst
  have hqs : Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ q p.1 + q p.2) :=
    hqf.add (hq.comp measurable_snd)
  have hki : (∫⁻ p, kp p ∂CircleMeasure.prod CircleMeasure) ≤ B * B * energy ν f := by
    calc
      _ = ∫⁻ p, k p ∂Measure.map (Prod.map (parameter scale) (parameter scale))
          (CircleMeasure.prod CircleMeasure) :=
        (lintegral_map hk ((parameter_measurable scale).prodMap (parameter_measurable scale))).symm
      _ ≤ ∫⁻ p, k p ∂((B * B) • ν.prod ν) :=
        lintegral_mono' (map_prod_le (parameter_measurable scale) (map_parameter_le_window hscale)) le_rfl
      _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul, energy, k]
  have hqi : (∫⁻ θ, q θ ∂CircleMeasure) ≤ B * squareIntegral ν f :=
    lintegral_parameter_le_window hscale (ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2))
  have hfst : (∫⁻ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi), q p.1
      ∂CircleMeasure.prod CircleMeasure) = ∫⁻ θ, q θ ∂CircleMeasure :=
    measurePreserving_fst.lintegral_comp hq
  have hsnd : (∫⁻ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi), q p.2
      ∂CircleMeasure.prod CircleMeasure) = ∫⁻ θ, q θ ∂CircleMeasure :=
    measurePreserving_snd.lintegral_comp hq
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (scale ^ 2) * kp p + ENNReal.ofReal (2 / δ ^ 2) * (q p.1 + q p.2)
        ∂CircleMeasure.prod CircleMeasure := by
      apply lintegral_mono
      intro p
      have H := ENNReal.ofReal_le_ofReal (kernel_periodize_le hscale hδ f hzero p)
      rwa [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (kernel_nonneg f _)) (by positivity),
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / δ ^ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at H
    _ = ENNReal.ofReal (scale ^ 2) * (∫⁻ p, kp p ∂CircleMeasure.prod CircleMeasure) +
        ENNReal.ofReal (2 / δ ^ 2) * ((∫⁻ θ, q θ ∂CircleMeasure) + (∫⁻ θ, q θ ∂CircleMeasure)) := by
      rw [lintegral_add_left hckp, lintegral_const_mul _ hkp,
        lintegral_const_mul _ hqs, lintegral_add_left hqf, hfst, hsnd]
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (scale ^ 2) * (B * B) * energy ν f +
        ENNReal.ofReal (2 / δ ^ 2) * (B * squareIntegral ν f + B * squareIntegral ν f)
      rw [mul_assoc (ENNReal.ofReal (scale ^ 2))]
      gcongr

end SteklovLean.BoundaryHalfEnergyPeriodization

section AxiomCheck

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.circleKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.circleKernel

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.circleKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.circleKernel_nonneg

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.measurable_circleKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.measurable_circleKernel

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.circleEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.circleEnergy

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.parameter_mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.parameter_mem_window

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.kernel_periodize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.kernel_periodize_le

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.map_parameter_le_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.map_parameter_le_window

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.lintegral_parameter_le_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.lintegral_parameter_le_window

/-- info: 'SteklovLean.BoundaryHalfEnergyPeriodization.circleEnergy_periodize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryHalfEnergyPeriodization.circleEnergy_periodize_le

end AxiomCheck
