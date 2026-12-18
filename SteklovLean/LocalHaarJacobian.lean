module

public import SteklovLean.AffineHaarWeakTransport
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Nonlinear local changes with the actual Haar comparison factor

A fixed linear comparison identifies the source and target vector spaces for
the Jacobian theorem. Its actual Haar factor is retained in the nonlinear
pushforward and Bochner change of variables. No unit factor is assumed.
-/

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.LocalHaarJacobian
open AffineHaarWeakTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

/-- The signed determinant after the specified linear identification. -/
def jacobian (x : E) : ℝ :=
  (((L.symm : F →L[ℝ] E).comp (fderiv ℝ e x)).toLinearMap).det

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem comparison_image :
    (L.symm ∘ e) '' e.source = L ⁻¹' e.target := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, comp_apply, L.apply_symm_apply] using e.map_source hy
  · intro hx
    refine ⟨e.symm (L x), e.map_target hx, ?_⟩
    simp only [comp_apply, e.right_inv hx, L.symm_apply_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem comparison_hasFDerivAt (he : DifferentiableOn ℝ e e.source)
    {x : E} (hx : x ∈ e.source) :
    HasFDerivAt (L.symm ∘ e) ((L.symm : F →L[ℝ] E).comp (fderiv ℝ e x)) x :=
  L.symm.hasFDerivAt.comp x ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt

omit [FiniteDimensional ℝ E] in
private theorem map_linear : Measure.map L μ = haarFactor μ ν L • ν := by
  have h := map_affine μ ν L 0
  have h0 : (affine L 0 : E → F) = L := by
    funext x
    simp only [affine_apply, add_zero]
  rwa [h0] at h

/-- The exact nonlinear pushforward. The original Haar factor and absolute
Jacobian remain explicit, and differentiability is needed only on the source. -/
theorem map_jacobian (he : DifferentiableOn ℝ e e.source) :
    Measure.map e ((μ.restrict e.source).withDensity
      (fun x ↦ ENNReal.ofReal |jacobian L e x|)) =
        haarFactor μ ν L • ν.restrict e.target := by
  have hf (x : E) (hx : x ∈ e.source) : HasFDerivWithinAt (L.symm ∘ e)
      ((L.symm : F →L[ℝ] E).comp (fderiv ℝ e x)) e.source x :=
    (comparison_hasFDerivAt L e he hx).hasFDerivWithinAt
  have hLM : MeasurableEmbedding (L : E → F) := L.toHomeomorph.measurableEmbedding
  have hinj : InjOn (L.symm ∘ e) e.source := L.symm.injective.comp_injOn e.injOn
  have h := map_withDensity_abs_det_fderiv_eq_addHaar μ e.open_source.measurableSet.nullMeasurableSet
    hf hinj
  rw [comparison_image L e] at h
  have hme : AEMeasurable (L.symm ∘ e) (μ.restrict e.source) :=
    (L.symm.continuous.comp_continuousOn e.continuousOn).aemeasurable e.open_source.measurableSet
  have hmw : AEMeasurable (L.symm ∘ e)
      ((μ.restrict e.source).withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|)) :=
    hme.mono_ac (withDensity_absolutelyContinuous _ _)
  have hh := congrArg (Measure.map L) h
  change Measure.map L (Measure.map (L.symm ∘ e)
    ((μ.restrict e.source).withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|))) =
      Measure.map L (μ.restrict (L ⁻¹' e.target)) at hh
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmw,
    ← hLM.restrict_map, map_linear μ ν L,
    Measure.restrict_smul] at hh
  have hc : (L ∘ (L.symm ∘ e) : E → F) = e := by
    funext x
    simp only [comp_apply, L.apply_symm_apply]
  rw [hc] at hh
  exact hh

/-- Restricting the actual map to its source gives a genuine measurable
embedding with the same exact weighted pushforward. -/
theorem map_restrict_jacobian (he : DifferentiableOn ℝ e e.source) :
    Measure.map (e.source.domRestrict e)
      ((μ.withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|)).comap
        (Subtype.val : e.source → E)) = haarFactor μ ν L • ν.restrict e.target := by
  have hf (x : E) (hx : x ∈ e.source) : HasFDerivWithinAt (L.symm ∘ e)
      ((L.symm : F →L[ℝ] E).comp (fderiv ℝ e x)) e.source x :=
    (comparison_hasFDerivAt L e he hx).hasFDerivWithinAt
  have h := restrict_map_withDensity_abs_det_fderiv_eq_addHaar μ e.open_source.measurableSet
    hf (L.symm.injective.comp_injOn e.injOn)
  rw [comparison_image L e] at h
  have hLM : MeasurableEmbedding (L : E → F) := L.toHomeomorph.measurableEmbedding
  have hm : Measurable (e.source.domRestrict (L.symm ∘ e)) :=
    (L.symm.continuous.comp e.isOpenEmbedding_restrict.continuous).measurable
  have hh := congrArg (Measure.map L) h
  rw [Measure.map_map L.continuous.measurable hm, ← hLM.restrict_map,
    map_linear μ ν L, Measure.restrict_smul] at hh
  have hc : L ∘ e.source.domRestrict (L.symm ∘ e) = e.source.domRestrict e := by
    funext x
    simp only [comp_apply, domRestrict_apply, L.apply_symm_apply]
  rw [hc] at hh
  exact hh

/-- Almost-everywhere statements transport in both directions without a
measurability premise on the predicate, when the actual Jacobian is nonzero. -/
theorem ae_target_iff (he : DifferentiableOn ℝ e e.source)
    (hj : ∀ x ∈ e.source, jacobian L e x ≠ 0) (P : F → Prop) :
    (∀ᵐ y ∂ν.restrict e.target, P y) ↔ ∀ᵐ x ∂μ.restrict e.source, P (e x) := by
  have hmap := e.isOpenEmbedding_restrict.measurableEmbedding.ae_map_iff
    (μ := (μ.withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|)).comap
      (Subtype.val : e.source → E)) (p := P)
  rw [map_restrict_jacobian μ ν L e he,
    Measure.ae_ennreal_smul_measure_iff (haarFactor_pos μ ν L).ne'] at hmap
  have hcoe := (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).ae_map_iff
    (μ := (μ.withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|)).comap
      (Subtype.val : e.source → E)) (p := fun x ↦ P (e x))
  rw [map_comap_subtype_coe e.open_source.measurableSet,
    restrict_withDensity e.open_source.measurableSet] at hcoe
  have hD : AEMeasurable (fun x ↦ ENNReal.ofReal |jacobian L e x|) (μ.restrict e.source) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ e.open_source.measurableSet
      (fun x hx ↦ (comparison_hasFDerivAt L e he hx).hasFDerivWithinAt)
  have hh := hmap.trans hcoe.symm
  rw [ae_withDensity_iff' hD] at hh
  constructor
  · intro h
    filter_upwards [hh.mp h, ae_restrict_mem e.open_source.measurableSet] with x hx hxs
    exact hx (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hj x hxs))).ne'
  · intro h
    exact hh.mpr (h.mono (fun _ hx _ ↦ hx))

/-- The inverse reading preserves all original source a.e. statements as well. -/
theorem ae_source_iff (he : DifferentiableOn ℝ e e.source)
    (hj : ∀ x ∈ e.source, jacobian L e x ≠ 0) (P : E → Prop) :
    (∀ᵐ x ∂μ.restrict e.source, P x) ↔ ∀ᵐ y ∂ν.restrict e.target, P (e.symm y) := by
  rw [ae_target_iff μ ν L e he hj]
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
  rw [e.left_inv hx]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Total Bochner change of variables with the exact factor. There is no
extra measurability or integrability assumption on the tested field. -/
theorem integral_target (he : DifferentiableOn ℝ e e.source) (g : F → V) :
    (haarFactor μ ν L).toReal • (∫ y in e.target, g y ∂ν) =
      ∫ x in e.source, |jacobian L e x| • g (e x) ∂μ := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ e.open_source.measurableSet
    (fun x hx ↦ (comparison_hasFDerivAt L e he hx).hasFDerivWithinAt)
    (L.symm.injective.comp_injOn e.injOn) (fun x ↦ g (L x))
  rw [comparison_image L e] at h
  have hLM : MeasurableEmbedding (L : E → F) := L.toHomeomorph.measurableEmbedding
  have hl := hLM.setIntegral_map (μ := μ) g e.target
  rw [map_linear μ ν L, Measure.restrict_smul, integral_smul_measure] at hl
  exact hl.trans (by simpa only [comp_apply, L.apply_symm_apply, jacobian] using h)

/-- Integrability transports with exactly the same actual Jacobian weight. -/
theorem integrableOn_target_iff (he : DifferentiableOn ℝ e e.source) (g : F → V) :
    IntegrableOn g e.target ν ↔
      IntegrableOn (fun x ↦ |jacobian L e x| • g (e x)) e.source μ := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ e.open_source.measurableSet
    (fun x hx ↦ (comparison_hasFDerivAt L e he hx).hasFDerivWithinAt)
    (L.symm.injective.comp_injOn e.injOn) (fun x ↦ g (L x))
  rw [comparison_image L e] at h
  have hLM : MeasurableEmbedding (L : E → F) := L.toHomeomorph.measurableEmbedding
  have hi : Integrable g (Measure.map L (μ.restrict (L ⁻¹' e.target))) ↔
      Integrable (g ∘ L) (μ.restrict (L ⁻¹' e.target)) := hLM.integrable_map_iff
  rw [← hLM.restrict_map, map_linear μ ν L,
    Measure.restrict_smul, integrable_smul_measure (haarFactor_pos μ ν L).ne'
      (haarFactor_ne_top μ ν L)] at hi
  exact hi.trans (by simpa only [Function.comp_def, L.apply_symm_apply, jacobian, IntegrableOn] using h)

end SteklovLean.LocalHaarJacobian

/-- info: 'SteklovLean.LocalHaarJacobian.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.jacobian

/-- info: 'SteklovLean.LocalHaarJacobian.map_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.map_jacobian

/-- info: 'SteklovLean.LocalHaarJacobian.map_restrict_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.map_restrict_jacobian

/-- info: 'SteklovLean.LocalHaarJacobian.ae_target_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.ae_target_iff

/-- info: 'SteklovLean.LocalHaarJacobian.ae_source_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.ae_source_iff

/-- info: 'SteklovLean.LocalHaarJacobian.integral_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.integral_target

/-- info: 'SteklovLean.LocalHaarJacobian.integrableOn_target_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarJacobian.integrableOn_target_iff
