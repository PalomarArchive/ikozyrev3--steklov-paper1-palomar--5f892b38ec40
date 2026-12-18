module

public import SteklovLean.AffineHaarWeakTransport
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace SteklovLean.AffineRestrictedIntegration
open AffineHaarWeakTransport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (a : F)
local notation "T" => affine L a

/-- Restricting to the actual affine image keeps the true Haar factor. -/
theorem map_restrict (S : Set E) :
    Measure.map T (μ.restrict S) = haarFactor μ ν L • ν.restrict (T '' S) := by
  have h := (T).toMeasurableEquiv.measurableEmbedding.restrict_map μ (T '' S)
  change (Measure.map T μ).restrict (T '' S) = Measure.map T (μ.restrict (T ⁻¹' T '' S)) at h
  rw [preimage_image_eq _ (T).injective] at h
  rw [map_affine μ ν L a, Measure.restrict_smul] at h
  exact h.symm

/-- Actual integrability and integrals transport on arbitrary restricted sets.
The positive finite Jacobian factor is derived, rather than set equal to one. -/
theorem integrable_integral (S : Set E) (f : E → ℝ) :
    (Integrable f (μ.restrict S) ↔ Integrable (f ∘ (T).symm) (ν.restrict (T '' S))) ∧
    (∫ x in S, f x ∂μ) = (haarFactor μ ν L).toReal *
      ∫ y in T '' S, f ((T).symm y) ∂ν := by
  have hi := (T).toMeasurableEquiv.measurableEmbedding.integrable_map_iff
    (μ := μ.restrict S) (g := f ∘ (T).symm)
  have he := (T).toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := μ.restrict S) (g := f ∘ (T).symm)
  change Integrable (f ∘ (T).symm) (Measure.map T (μ.restrict S)) ↔
    Integrable ((f ∘ (T).symm) ∘ T) (μ.restrict S) at hi
  change (∫ y, (f ∘ (T).symm) y ∂Measure.map T (μ.restrict S)) =
    ∫ x, f ((T).symm (T x)) ∂μ.restrict S at he
  rw [map_restrict μ ν L a S,
    integrable_smul_measure (haarFactor_pos μ ν L).ne' (haarFactor_ne_top μ ν L)] at hi
  rw [map_restrict μ ν L a S, integral_smul_measure] at he
  constructor
  · simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using hi.symm
  · simpa only [Function.comp_def, Homeomorph.symm_apply_apply, smul_eq_mul] using he.symm

/-- Lp membership of scalar or tensor data under the actual affine map,
with its positive finite Haar factor retained and canceled. -/
theorem memLp {V : Type*} [NormedAddCommGroup V] (S : Set E) (f : E → V) (p : ℝ≥0∞) :
    MemLp f p (μ.restrict S) ↔ MemLp (f ∘ (T).symm) p (ν.restrict (T '' S)) := by
  have hm := (T).toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff
    (μ := μ.restrict S) (g := f ∘ (T).symm) (p := p)
  change MemLp (f ∘ (T).symm) p (Measure.map T (μ.restrict S)) ↔
    MemLp ((f ∘ (T).symm) ∘ T) p (μ.restrict S) at hm
  rw [map_restrict μ ν L a S] at hm
  simp only [Function.comp_def, Homeomorph.symm_apply_apply] at hm
  constructor
  · intro hf
    have hh := (hm.mpr hf).smul_measure
      (show (haarFactor μ ν L)⁻¹ ≠ (⊤ : ℝ≥0∞) from
        ENNReal.inv_ne_top.mpr (haarFactor_pos μ ν L).ne')
    simpa only [Function.comp_def, smul_smul, ENNReal.inv_mul_cancel (haarFactor_pos μ ν L).ne'
      (haarFactor_ne_top μ ν L), one_smul] using hh
  · intro hf
    exact hm.mp (hf.smul_measure (haarFactor_ne_top μ ν L))

/-- Move a centered Lp representative back to its actual model coordinates. -/
theorem uncenter_memLp {V : Type*} [NormedAddCommGroup V] (K : Set F) (f : F → V) (p : ℝ≥0∞) :
    MemLp (f ∘ T) p (μ.restrict ((T).symm '' K)) ↔ MemLp f p (ν.restrict K) := by
  have h := memLp μ ν L a ((T).symm '' K) (f ∘ T) p
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply, Set.image_image,
    Set.image_id'] using h

/-- An equality of source integrals transfers with cancellation of the SAME
strictly positive Haar factor on both sides. -/
theorem equation (S : Set E) (f g : E → ℝ)
    (h : (∫ x in S, f x ∂μ) = ∫ x in S, g x ∂μ) :
    (∫ y in T '' S, f ((T).symm y) ∂ν) = ∫ y in T '' S, g ((T).symm y) ∂ν := by
  rw [(integrable_integral μ ν L a S f).2, (integrable_integral μ ν L a S g).2] at h
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos μ ν L).ne', haarFactor_ne_top μ ν L⟩) h

end SteklovLean.AffineRestrictedIntegration

/-- info: 'SteklovLean.AffineRestrictedIntegration.map_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineRestrictedIntegration.map_restrict

/-- info: 'SteklovLean.AffineRestrictedIntegration.integrable_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineRestrictedIntegration.integrable_integral

/-- info: 'SteklovLean.AffineRestrictedIntegration.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineRestrictedIntegration.equation

/-- info: 'SteklovLean.AffineRestrictedIntegration.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineRestrictedIntegration.memLp

/-- info: 'SteklovLean.AffineRestrictedIntegration.uncenter_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineRestrictedIntegration.uncenter_memLp
