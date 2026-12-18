module

public import SteklovLean.BoundaryInverseParameter

@[expose] public section

/-!
# Local line energy controlled by the original circle field

The actual inverse angle contracts distances by the affine factor. Together
with its proved measure formula this bounds the source energies required by
the physical chart pullback, without assuming any norm estimate for that map.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryInverseHalfEnergy

open BoundaryInverseParameter BoundaryHalfEnergyPeriodization BoundaryRealL2
open BoundaryLineHalfEnergy BoundaryLineHalfEnergyLocalization

/-- The quotient metric controls the local real-line kernel, including
pairs whose inverse angles coincide. -/
theorem kernel_angleParameter_le {scale : ℝ} (hscale : 0 < scale)
    (g : AddCircle (2 * Real.pi) → ℝ) (p : ℝ × ℝ) :
    kernel (g ∘ angleParameter scale) p ≤ scale⁻¹ ^ 2 *
      circleKernel g (angleParameter scale p.1, angleParameter scale p.2) := by
  rcases p with ⟨s, t⟩
  by_cases he : angleParameter scale s = angleParameter scale t
  · simp only [kernel, circleKernel, comp_apply, he, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, le_refl]
  have hst : s ≠ t := fun h ↦ he (congrArg (angleParameter scale) h)
  have hd : 0 < dist s t ^ 2 := sq_pos_of_pos (dist_pos.mpr hst)
  have hi : 0 < dist (angleParameter scale s) (angleParameter scale t) ^ 2 := sq_pos_of_pos (dist_pos.mpr he)
  have hdist := pow_le_pow_left₀ dist_nonneg ((angleParameter_lipschitz scale).dist_le_mul s t) 2
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale), mul_pow] at hdist
  dsimp only [kernel, circleKernel, comp_apply]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd hi).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hdist (sq_nonneg ‖g (angleParameter scale s) - g (angleParameter scale t)‖)]

/-- The actual source local energy is bounded by full circle energy with
the squared measure factor and the inverse affine metric factor. -/
theorem energy_angleParameter_le {scale : ℝ} (hscale : 0 < scale) {K : Set ℝ}
    (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi))
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Measurable g) :
    energy (volume.restrict K) (g ∘ angleParameter scale) ≤
      ENNReal.ofReal (scale⁻¹ ^ 2) *
        (ENNReal.ofReal (2 * Real.pi * scale) * ENNReal.ofReal (2 * Real.pi * scale)) * circleEnergy g := by
  let B := ENNReal.ofReal (2 * Real.pi * scale)
  let k := fun p ↦ ENNReal.ofReal (circleKernel g p)
  have hk : Measurable k := ENNReal.measurable_ofReal.comp (measurable_circleKernel hg)
  have hkp : Measurable (fun p : ℝ × ℝ ↦ k (angleParameter scale p.1, angleParameter scale p.2)) :=
    hk.comp ((angleParameter_measurable scale).prodMap (angleParameter_measurable scale))
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (scale⁻¹ ^ 2) * k (angleParameter scale p.1, angleParameter scale p.2)
        ∂(volume.restrict K).prod (volume.restrict K) := by
      apply lintegral_mono
      intro p
      dsimp only [k]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (kernel_angleParameter_le hscale g p)
    _ = ENNReal.ofReal (scale⁻¹ ^ 2) *
        ∫⁻ p, k p ∂Measure.map (Prod.map (angleParameter scale) (angleParameter scale))
          ((volume.restrict K).prod (volume.restrict K)) := by
      rw [lintegral_const_mul _ hkp]
      congr 1
      exact (lintegral_map hk ((angleParameter_measurable scale).prodMap (angleParameter_measurable scale))).symm
    _ ≤ ENNReal.ofReal (scale⁻¹ ^ 2) * ∫⁻ p, k p ∂((B * B) • CircleMeasure.prod CircleMeasure) := by
      gcongr
      exact map_prod_le (angleParameter_measurable scale) (map_angleParameter_le hscale hKI)
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul, circleEnergy, k, B, mul_assoc]

theorem squareIntegral_angleParameter_le {scale : ℝ} (hscale : 0 < scale) {K : Set ℝ}
    (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi))
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Measurable g) :
    squareIntegral (volume.restrict K) (g ∘ angleParameter scale) ≤
      ENNReal.ofReal (2 * Real.pi * scale) * ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure := by
  have hq : Measurable (fun θ ↦ ENNReal.ofReal (‖g θ‖ ^ 2)) := ENNReal.measurable_ofReal.comp (hg.norm.pow_const 2)
  calc
    _ = ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂Measure.map (angleParameter scale) (volume.restrict K) :=
      (lintegral_map hq (angleParameter_measurable scale)).symm
    _ ≤ ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂(ENNReal.ofReal (2 * Real.pi * scale) • CircleMeasure) :=
      lintegral_mono' (map_angleParameter_le hscale hKI) le_rfl
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul]

/-- One finite real constant bounds both required local source energies
before any circle field is supplied. -/
theorem exists_energy_bound {scale : ℝ} (hscale : 0 < scale) {K : Set ℝ}
    (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : AddCircle (2 * Real.pi) → ℝ, Measurable g →
      energy (volume.restrict K) (g ∘ angleParameter scale) +
          squareIntegral (volume.restrict K) (g ∘ angleParameter scale) ≤
        ENNReal.ofReal C * (circleEnergy g + ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure) := by
  let B := ENNReal.ofReal (2 * Real.pi * scale)
  let A := ENNReal.ofReal (scale⁻¹ ^ 2) * (B * B)
  have hB : B < ∞ := ENNReal.ofReal_lt_top
  have hA : A < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hB hB)
  have hAB : A + B < ∞ := ENNReal.add_lt_top.mpr ⟨hA, hB⟩
  refine ⟨(A + B).toReal, ENNReal.toReal_nonneg, fun g hg ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hAB.ne]
  calc
    _ ≤ A * circleEnergy g + B * ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure :=
      add_le_add (energy_angleParameter_le hscale hKI hg) (squareIntegral_angleParameter_le hscale hKI hg)
    _ ≤ (A + B) * circleEnergy g + (A + B) * ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂CircleMeasure := by
      have hleft : A ≤ A + B := le_add_right le_rfl
      have hright : B ≤ A + B := le_add_left le_rfl
      gcongr
    _ = _ := by rw [mul_add]

end SteklovLean.BoundaryInverseHalfEnergy

section AxiomCheck

/-- info: 'SteklovLean.BoundaryInverseHalfEnergy.kernel_angleParameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseHalfEnergy.kernel_angleParameter_le

/-- info: 'SteklovLean.BoundaryInverseHalfEnergy.energy_angleParameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseHalfEnergy.energy_angleParameter_le

/-- info: 'SteklovLean.BoundaryInverseHalfEnergy.squareIntegral_angleParameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseHalfEnergy.squareIntegral_angleParameter_le

/-- info: 'SteklovLean.BoundaryInverseHalfEnergy.exists_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseHalfEnergy.exists_energy_bound

end AxiomCheck
