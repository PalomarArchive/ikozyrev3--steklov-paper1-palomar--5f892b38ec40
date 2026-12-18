module

public import SteklovLean.FinitePoissonClassicalCompactEnergy

@[expose] public section

/-!
# Compact collar energy after a fixed coordinate plateau

This module integrates the complete two-jet Leibniz estimate.  A fixed smooth multiplier may be
inserted into the physically scaled periodic Poisson scalar at a cost depending only on its
two-jet over the compact collar rectangle.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff ENNReal

namespace SteklovLean.FinitePoissonPlateauCompactEnergy

open HalfSpaceW22Extension FullChartPlateauJetMultiplier ScaledClassicalJet
open FinitePoissonClassicalCompactEnergy
open HalfSpaceSmoothGreenWitness
open FinitePoissonClassicalJet FiniteCircleSobolevSynthesis

/-- A fixed physical-coordinate multiplier times a scalar written in normal-angle coordinates. -/
def scaledPlateauProduct (φ : CoordinatePlane → ℝ) (scale : ℝ)
    (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  fun x ↦ φ x * f (physicalAngleMap scale x)

/-- Tangential compact-slice energy of the plateau-multiplied physical scalar. -/
def compactPlateauScaledSliceEnergy (scale : ℝ) (K : Set ℝ)
    (φ f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ t in K, energy (classicalJet (scaledPlateauProduct φ scale f) (cle.symm (s, t)))

/-- The plateau-multiplied compact slice energy varies continuously in the normal variable. -/
theorem compactPlateauScaledSliceEnergy_continuous
    {φ f : CoordinatePlane → ℝ} (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ ∞ f)
    (scale : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    Continuous (compactPlateauScaledSliceEnergy scale K φ f) := by
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hprod : ContDiff ℝ 2 (scaledPlateauProduct φ scale f) := by
    exact hφ.mul ((hf.comp hmap).of_le (by norm_num))
  have hj : Continuous (fun p : ℝ × ℝ ↦
      energy (classicalJet (scaledPlateauProduct φ scale f) (cle.symm p))) :=
    (continuous_energy_classicalJet hprod).comp cle.symm.continuous
  exact continuous_parametric_integral_of_continuous hj hK

/-- On a compact collar rectangle, insertion of one fixed `C²` multiplier costs a single
geometry-dependent constant in the integrated ordered `W²,²` energy. -/
theorem exists_integral_compactPlateauScaledEnergy_le
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a scale : ℝ} (ha : 0 ≤ a) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (f : CoordinatePlane → ℝ), ContDiff ℝ ∞ f →
        (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ f s) ≤
          70 * C ^ 2 *
            ∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K f s := by
  let L : Set CoordinatePlane := cle.symm '' (Icc (0 : ℝ) a ×ˢ K)
  have hL : IsCompact L :=
    ((isCompact_Icc.prod hK).image cle.symm.continuous)
  obtain ⟨C, hC, hmul⟩ := exists_energy_classicalJet_mul_le hL hφ
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hscaled : ContDiff ℝ 2 (f ∘ physicalAngleMap scale) :=
    (hf.comp hmap).of_le (by norm_num)
  have hslice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      compactPlateauScaledSliceEnergy scale K φ f s ≤
        70 * C ^ 2 * compactClassicalScaledSliceEnergy scale K f s := by
    have hpcont : Continuous (fun t ↦
        energy (classicalJet (scaledPlateauProduct φ scale f) (cle.symm (s, t)))) :=
      (continuous_energy_classicalJet (hφ.mul hscaled)).comp
        (cle.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have hfcont : Continuous (fun t ↦
        energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))) :=
      (continuous_energy_classicalJet hscaled).comp
        (cle.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have hpint : IntegrableOn (fun t ↦
        energy (classicalJet (scaledPlateauProduct φ scale f) (cle.symm (s, t)))) K :=
      hpcont.continuousOn.integrableOn_compact hK
    have hfint : IntegrableOn (fun t ↦
        70 * C ^ 2 * energy
          (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))) K :=
      (hfcont.const_mul _).continuousOn.integrableOn_compact hK
    unfold compactPlateauScaledSliceEnergy compactClassicalScaledSliceEnergy
    calc
      _ ≤ ∫ t in K, 70 * C ^ 2 *
          energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t))) := by
        apply setIntegral_mono_on hpint hfint hK.measurableSet
        intro t ht
        rw [show classicalJet (scaledPlateauProduct φ scale f) (cle.symm (s, t)) =
            productJet (classicalJet φ (cle.symm (s, t)))
              (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t))) by
          exact classicalJet_mul hφ hscaled (cle.symm (s, t))]
        apply hmul (cle.symm (s, t))
        exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
      _ = 70 * C ^ 2 * ∫ t in K,
          energy (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t))) := by
        rw [MeasureTheory.integral_const_mul]
  have hleft : IntervalIntegrable (compactPlateauScaledSliceEnergy scale K φ f)
      volume 0 a :=
    (compactPlateauScaledSliceEnergy_continuous hφ hf scale hK).intervalIntegrable 0 a
  have hright : IntervalIntegrable (fun s ↦
      70 * C ^ 2 * compactClassicalScaledSliceEnergy scale K f s) volume 0 a :=
    ((compactClassicalScaledSliceEnergy_continuous hf scale hK).const_mul
      (70 * C ^ 2)).intervalIntegrable 0 a
  calc
    (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ f s) ≤
        ∫ s in (0 : ℝ)..a,
          70 * C ^ 2 * compactClassicalScaledSliceEnergy scale K f s :=
      intervalIntegral.integral_mono_on ha hleft hright hslice
    _ = 70 * C ^ 2 *
        ∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K f s := by
      rw [intervalIntegral.integral_const_mul]

/-- The fixed plateau preserves the uniform boundary-norm estimate for every finite Poisson
truncation.  Its constant is independent of the datum, boundary component, and cutoff index. -/
theorem exists_integral_compactPlateauFinitePoissonEnergy_le_boundaryNorm
    {r : ℕ} {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Data r (3 / 2)) (i : Fin r) (N : ℕ),
      (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ
        (unscaledFinitePoisson ha g N i) s) ≤ B * ‖g i‖ ^ 2 := by
  obtain ⟨C, hC, hplateau⟩ :=
    exists_integral_compactPlateauScaledEnergy_le hφ ha.le hK
  obtain ⟨D, hD, hpoisson⟩ :=
    exists_integral_compactClassicalFinitePoissonEnergy_le_boundaryNorm ha hscale hK
  refine ⟨70 * C ^ 2 * D, mul_nonneg (by positivity) hD, fun g i N ↦ ?_⟩
  calc
    (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ
        (unscaledFinitePoisson ha g N i) s) ≤
        70 * C ^ 2 * ∫ s in (0 : ℝ)..a,
          compactClassicalScaledSliceEnergy scale K
            (unscaledFinitePoisson ha g N i) s :=
      hplateau _ (unscaledFinitePoisson_smooth ha g N i)
    _ ≤ 70 * C ^ 2 * (D * ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hpoisson g i N) (by positivity)
    _ = 70 * C ^ 2 * D * ‖g i‖ ^ 2 := by ring

end SteklovLean.FinitePoissonPlateauCompactEnergy

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonPlateauCompactEnergy.compactPlateauScaledSliceEnergy_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonPlateauCompactEnergy.compactPlateauScaledSliceEnergy_continuous

/-- info: 'SteklovLean.FinitePoissonPlateauCompactEnergy.exists_integral_compactPlateauScaledEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonPlateauCompactEnergy.exists_integral_compactPlateauScaledEnergy_le

/-- info: 'SteklovLean.FinitePoissonPlateauCompactEnergy.exists_integral_compactPlateauFinitePoissonEnergy_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonPlateauCompactEnergy.exists_integral_compactPlateauFinitePoissonEnergy_le_boundaryNorm

end AxiomCheck
