module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Half-order difference energy in the real boundary parameter

The nonnegative double integral is used before any finiteness assumption.
A Lipschitz parameter map with a bounded pushforward measure controls
the actual pulled-back kernel by the original kernel on the target measure.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryLineHalfEnergy

/-- The genuine H¹/² difference kernel, with its harmless zero value on the diagonal. -/
def kernel (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖f p.1 - f p.2‖ ^ 2 / dist p.1 p.2 ^ 2

theorem kernel_nonneg (f : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ kernel f p := by
  unfold kernel
  positivity

theorem measurable_kernel {f : ℝ → ℝ} (hf : Measurable f) : Measurable (kernel f) :=
  (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2).div
    ((measurable_fst.dist measurable_snd).pow_const 2)

/-- Nonnegative energy; an infinite value is retained rather than collapsed to a real integral. -/
def energy (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (kernel f p) ∂(μ.prod μ)

theorem kernel_congr_ae {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ}
    (h : f =ᵐ[μ] g) : kernel f =ᵐ[μ.prod μ] kernel g := by
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp h
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp h
  filter_upwards [hfst, hsnd] with p hp hq
  simp only [comp_apply] at hp hq
  simp only [kernel, hp, hq]

theorem energy_congr_ae {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ}
    (h : f =ᵐ[μ] g) : energy μ f = energy μ g :=
  lintegral_congr_ae ((kernel_congr_ae h).fun_comp ENNReal.ofReal)

/-- Lipschitz control bounds the transformed singular kernel, including
pairs with coincident images. No nonzero numerator or injectivity is assumed. -/
theorem kernel_comp_le {K : Set ℝ} {φ : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L φ K) (f : ℝ → ℝ) {s t : ℝ} (hs : s ∈ K) (ht : t ∈ K) :
    kernel (f ∘ φ) (s, t) ≤ (L : ℝ) ^ 2 * kernel f (φ s, φ t) := by
  by_cases he : φ s = φ t
  · simp only [kernel, comp_apply, he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, mul_zero, le_refl]
  have hst : s ≠ t := fun h ↦ he (congrArg φ h)
  have hd : 0 < dist s t ^ 2 := sq_pos_of_pos (dist_pos.mpr hst)
  have hi : 0 < dist (φ s) (φ t) ^ 2 := sq_pos_of_pos (dist_pos.mpr he)
  have hdist := pow_le_pow_left₀ dist_nonneg (hL.dist_le_mul s hs t ht) 2
  rw [mul_pow] at hdist
  dsimp only [kernel, comp_apply]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd hi).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hdist (sq_nonneg ‖f (φ s) - f (φ t)‖)]

/-- The product pushforward is bounded by the square of the one-variable
measure bound. This is the measure step in the fractional norm estimate. -/
theorem map_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {φ : α → β}
    (hφ : Measurable φ) {B : ℝ≥0∞} (hB : Measure.map φ μ ≤ B • ν) :
    Measure.map (Prod.map φ φ) (μ.prod μ) ≤ (B * B) • (ν.prod ν) := by
  rw [← Measure.map_prod_map μ μ hφ hφ]
  calc
    _ ≤ (B • ν).prod (B • ν) := Measure.prod_mono hB hB
    _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

/-- The actual local double energy is controlled solely by source energy,
the Lipschitz bound and the pushforward measure bound. -/
theorem energy_comp_le {K : Set ℝ} (hK : MeasurableSet K) {ν : Measure ℝ} [SFinite ν]
    {φ : ℝ → ℝ} (hφ : Measurable φ) {L : ℝ≥0} (hL : LipschitzOnWith L φ K)
    {B : ℝ≥0∞} (hB : Measure.map φ (volume.restrict K) ≤ B • ν)
    {f : ℝ → ℝ} (hf : Measurable f) :
    energy (volume.restrict K) (f ∘ φ) ≤ ENNReal.ofReal ((L : ℝ) ^ 2) * (B * B) * energy ν f := by
  have hprod := map_prod_le hφ hB
  have hk : Measurable (fun p ↦ ENNReal.ofReal (kernel f p)) :=
    ENNReal.measurable_ofReal.comp (measurable_kernel hf)
  have hkp : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (kernel f (φ p.1, φ p.2))) :=
    hk.comp (hφ.prodMap hφ)
  have hs : ∀ᵐ p ∂((volume.restrict K).prod (volume.restrict K)), p.1 ∈ K ∧ p.2 ∈ K := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict K) (ν := volume.restrict K)).ae
      (ae_restrict_mem hK)
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict K) (ν := volume.restrict K)).ae
      (ae_restrict_mem hK)
    exact hfst.and hsnd
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal ((L : ℝ) ^ 2) * ENNReal.ofReal (kernel f (φ p.1, φ p.2))
        ∂((volume.restrict K).prod (volume.restrict K)) := by
      apply lintegral_mono_ae
      filter_upwards [hs] with p hp
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (kernel_comp_le hL f hp.1 hp.2)
    _ = ENNReal.ofReal ((L : ℝ) ^ 2) *
        ∫⁻ p, ENNReal.ofReal (kernel f p)
          ∂Measure.map (Prod.map φ φ) ((volume.restrict K).prod (volume.restrict K)) := by
      rw [lintegral_const_mul _ hkp]
      congr 1
      exact (lintegral_map hk (hφ.prodMap hφ)).symm
    _ ≤ ENNReal.ofReal ((L : ℝ) ^ 2) *
        ∫⁻ p, ENNReal.ofReal (kernel f p) ∂((B * B) • (ν.prod ν)) := by
      gcongr
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul, energy, mul_assoc]

end SteklovLean.BoundaryLineHalfEnergy

section AxiomCheck

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.kernel

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.kernel_nonneg

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.measurable_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.measurable_kernel

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.energy

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.kernel_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.kernel_congr_ae

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.energy_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.energy_congr_ae

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.kernel_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.kernel_comp_le

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.map_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.map_prod_le

/-- info: 'SteklovLean.BoundaryLineHalfEnergy.energy_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineHalfEnergy.energy_comp_le

end AxiomCheck
