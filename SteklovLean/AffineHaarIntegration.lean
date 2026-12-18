module

public import SteklovLean.AffineHaarWeakTransport
public import SteklovLean.ChartOverlap

@[expose] public section

/-! # Exact integrals and weighted measures under the actual affine Haar map
The scaling factor is derived from the prescribed Haar measures. It is not
silently identified with one. These formulas apply to the original chart
readings and to the original Riemannian densities.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace SteklovLean.AffineHaarIntegration
open AffineHaarWeakTransport

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] D) (a : D)

omit [FiniteDimensional ℝ E] in
/-- Integrability is preserved by the true affine change of variables. -/
theorem integrable_comp (f : D → ℝ) :
    Integrable (f ∘ affine L a) μ ↔ Integrable f ν := by
  have h := (affine L a).measurableEmbedding.integrable_map_iff (μ := μ) (g := f)
  rw [map_affine μ ν L a,
    integrable_smul_measure (haarFactor_pos μ ν L).ne' (haarFactor_ne_top μ ν L)] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- The coordinate integral carries the exact, derived Haar factor. -/
theorem integral_comp (f : D → ℝ) :
    (∫ x, f (affine L a x) ∂μ) = (haarFactor μ ν L).toReal * ∫ y, f y ∂ν := by
  have h := (affine L a).measurableEmbedding.integral_map (μ := μ) f
  rw [map_affine μ ν L a, integral_smul_measure, smul_eq_mul] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- The inverse-coordinate reading is integrable for exactly the same inputs. -/
theorem integrable_inverse (f : E → ℝ) :
    Integrable (f ∘ (affine L a).symm) ν ↔ Integrable f μ := by
  have h := integrable_comp μ ν L a (f ∘ (affine L a).symm)
  simpa only [comp_def, Homeomorph.symm_apply_apply] using h.symm

omit [FiniteDimensional ℝ E] in
/-- The inverse-coordinate integral, with its normalization kept explicit. -/
theorem integral_inverse (f : E → ℝ) :
    (haarFactor μ ν L).toReal * (∫ y, f ((affine L a).symm y) ∂ν) = ∫ x, f x ∂μ := by
  have h := integral_comp μ ν L a (f ∘ (affine L a).symm)
  simpa only [comp_apply, Homeomorph.symm_apply_apply] using h.symm

omit [FiniteDimensional ℝ E] in
/-- Restricting the source corresponds to restricting the true affine image. -/
theorem map_restrict (S : Set E) :
    Measure.map (affine L a) (μ.restrict S) =
      haarFactor μ ν L • ν.restrict (affine L a '' S) := by
  have h := (affine L a).measurableEmbedding.restrict_map μ (affine L a '' S)
  rw [preimage_image_eq _ (affine L a).injective, map_affine μ ν L a,
    Measure.restrict_smul] at h
  exact h.symm

/-- The same exact factor transports a measurable density on any chart piece. -/
theorem map_withDensity_restrict {w : E → ℝ≥0∞} (hw : Measurable w) (S : Set E) :
    Measure.map (affine L a) ((μ.withDensity w).restrict S) =
      haarFactor μ ν L • ((ν.restrict (affine L a '' S)).withDensity
        (w ∘ (affine L a).symm)) := by
  have h := SteklovLean.map_withDensity_comp
    ((affine L a).continuous.measurable.aemeasurable (μ := μ.restrict S))
    (hw.comp (affine L a).symm.continuous.measurable)
  have he : (w ∘ (affine L a).symm) ∘ affine L a = w := by
    funext x
    simp only [comp_apply, Homeomorph.symm_apply_apply]
  rw [he, map_restrict μ ν L a S, withDensity_smul_measure] at h
  simpa only [restrict_withDensity'] using h

end SteklovLean.AffineHaarIntegration

/-- info: 'SteklovLean.AffineHaarIntegration.integrable_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.integrable_comp

/-- info: 'SteklovLean.AffineHaarIntegration.integral_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.integral_comp

/-- info: 'SteklovLean.AffineHaarIntegration.integrable_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.integrable_inverse

/-- info: 'SteklovLean.AffineHaarIntegration.integral_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.integral_inverse

/-- info: 'SteklovLean.AffineHaarIntegration.map_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.map_restrict

/-- info: 'SteklovLean.AffineHaarIntegration.map_withDensity_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineHaarIntegration.map_withDensity_restrict
