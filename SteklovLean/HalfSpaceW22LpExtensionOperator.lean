module

public import SteklovLean.HalfSpaceW22ExtensionOperator
public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# The reflected half-space extension on `L²` classes

The pointwise three-scale reflection is promoted here to a bounded linear operator on ambient
`L²` classes.  This is the operator form needed to compose the geometric boundary chart jet with
the whole-plane Fourier Rellich theorem.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace SteklovLean.HalfSpaceW22LpExtensionOperator

open HalfSpaceW22Extension HalfSpaceW22ExtensionOperator HalfSpaceW22SeamClosure

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)

private theorem normalRescale_quasiMeasurePreserving {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (normalRescale r) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional (normalRescale r)).measurable, ?_⟩
  rw [map_normalRescale_volume hr]
  exact Measure.smul_absolutelyContinuous

/-- Reflection respects ambient almost-everywhere equality. -/
theorem reflectedJetExtension_congr_ae (order : ℕ) {f g : CoordinatePlane → ℝ}
    (hfg : f =ᵐ[volume] g) :
    reflectedJetExtension order f =ᵐ[volume] reflectedJetExtension order g := by
  have h1 := Measure.QuasiMeasurePreserving.ae_eq_comp (normalRescale_quasiMeasurePreserving (r := 1) (by norm_num)) hfg
  have h2 := Measure.QuasiMeasurePreserving.ae_eq_comp (normalRescale_quasiMeasurePreserving (r := 2) (by norm_num)) hfg
  have h3 := Measure.QuasiMeasurePreserving.ae_eq_comp (normalRescale_quasiMeasurePreserving (r := 3) (by norm_num)) hfg
  filter_upwards [hfg, h1, h2, h3] with x hx hx1 hx2 hx3
  by_cases hxu : 0 ≤ x 0
  · simp only [reflectedJetExtension, hxu, ite_true]
    exact hx
  · simp only [reflectedJetExtension, reflectedLowerJet, hxu, ite_false] at ⊢
    change f (normalRescale 1 x) = g (normalRescale 1 x) at hx1
    change f (normalRescale 2 x) = g (normalRescale 2 x) at hx2
    change f (normalRescale 3 x) = g (normalRescale 3 x) at hx3
    rw [hx1, hx2, hx3]

/-- The reflected representative of an ambient `L²` class remains in ambient `L²`. -/
theorem reflectedMemLp (order : ℕ) (f : PlaneL2) :
    MemLp (reflectedJetExtension order (f : CoordinatePlane → ℝ)) 2 volume :=
  memLp_reflectedJetExtension order (Lp.memLp f |>.restrict upperHalfPlane)

/-- Pointwise reflection, interpreted as a linear map on `L²` equivalence classes. -/
def reflectedLpLinear (order : ℕ) : PlaneL2 →ₗ[ℝ] PlaneL2 where
  toFun f := (reflectedMemLp order f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add (reflectedMemLp order f) (reflectedMemLp order g)]
    apply MemLp.toLp_congr
    exact (reflectedJetExtension_congr_ae order (Lp.coeFn_add f g)).trans
      (.of_eq (reflectedJetExtension_add order (f : CoordinatePlane → ℝ) g))
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (reflectedMemLp order f)]
    apply MemLp.toLp_congr
    exact (reflectedJetExtension_congr_ae order (Lp.coeFn_smul c f)).trans
      (.of_eq (reflectedJetExtension_smul order c (f : CoordinatePlane → ℝ)))

theorem norm_reflectedLpLinear_le (order : ℕ) (f : PlaneL2) :
    ‖reflectedLpLinear order f‖ ≤
      (reflectedJetL2Constant order).toReal * ‖f‖ := by
  change ‖(reflectedMemLp order f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
    (ENNReal.mul_ne_top (reflectedJetL2Constant_ne_top order) (Lp.eLpNorm_ne_top f))
  exact (eLpNorm_reflectedJetExtension_le order (Lp.memLp f |>.restrict upperHalfPlane)).trans
    (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure (f : CoordinatePlane → ℝ)
      Measure.restrict_le_self) bot_le)

/-- The bounded linear `L²` reflection operator of derivative order `order`. -/
def reflectedLp (order : ℕ) : PlaneL2 →L[ℝ] PlaneL2 :=
  (reflectedLpLinear order).mkContinuous (reflectedJetL2Constant order).toReal
    (norm_reflectedLpLinear_le order)

theorem reflectedLp_coe_ae (order : ℕ) (f : PlaneL2) :
    (reflectedLp order f : CoordinatePlane → ℝ) =ᵐ[volume]
      reflectedJetExtension order (f : CoordinatePlane → ℝ) :=
  (reflectedMemLp order f).coeFn_toLp

/-- The `Lp` reflection has the same quantitative bound as the pointwise extension, measured
only on the physical upper half-plane.  This form can be applied independently to the value,
the two first slots, and the four ordered second slots of a coordinate jet. -/
theorem eLpNorm_reflectedLp_le_upper (order : ℕ) (f : PlaneL2) :
    eLpNorm (reflectedLp order f : CoordinatePlane → ℝ) 2 volume ≤
      reflectedJetL2Constant order *
        eLpNorm (f : CoordinatePlane → ℝ) 2 (volume.restrict upperHalfPlane) := by
  rw [eLpNorm_congr_ae (reflectedLp_coe_ae order f)]
  exact eLpNorm_reflectedJetExtension_le order (Lp.memLp f |>.restrict upperHalfPlane)

/-- Real-norm form of `eLpNorm_reflectedLp_le_upper`. -/
theorem norm_reflectedLp_le_upper (order : ℕ) (f : PlaneL2) :
    ‖reflectedLp order f‖ ≤
      (reflectedJetL2Constant order).toReal *
        (eLpNorm (f : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane)).toReal := by
  rw [Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
    (ENNReal.mul_ne_top (reflectedJetL2Constant_ne_top order)
      ((Lp.memLp f |>.restrict upperHalfPlane).eLpNorm_ne_top))
  exact eLpNorm_reflectedLp_le_upper order f

/-- Squared real-norm form, ready to sum over the seven coordinate-jet slots. -/
theorem norm_reflectedLp_sq_le_upper (order : ℕ) (f : PlaneL2) :
    ‖reflectedLp order f‖ ^ 2 ≤
      (reflectedJetL2Constant order).toReal ^ 2 *
        (eLpNorm (f : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane)).toReal ^ 2 := by
  have h := norm_reflectedLp_le_upper order f
  have hC : 0 ≤ (reflectedJetL2Constant order).toReal := ENNReal.toReal_nonneg
  have hf : 0 ≤ (eLpNorm (f : CoordinatePlane → ℝ) 2
      (volume.restrict upperHalfPlane)).toReal := ENNReal.toReal_nonneg
  have hprod : 0 ≤ (reflectedJetL2Constant order).toReal *
      (eLpNorm (f : CoordinatePlane → ℝ) 2
        (volume.restrict upperHalfPlane)).toReal := mul_nonneg hC hf
  nlinarith [norm_nonneg (reflectedLp order f)]

/-- A compact set containing all points sampled by the three-scale reflection of `S`. -/
def reflectedSupport (S : Set CoordinatePlane) : Set CoordinatePlane :=
  S ∪ (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm '' S ∪
    (normalRescaleContinuousLinearEquiv 2 (by norm_num)).symm '' S ∪
      (normalRescaleContinuousLinearEquiv 3 (by norm_num)).symm '' S

theorem reflectedSupport_compact {S : Set CoordinatePlane} (hS : IsCompact S) :
    IsCompact (reflectedSupport S) := by
  exact (((hS.union (hS.image
    (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm.continuous)).union
      (hS.image (normalRescaleContinuousLinearEquiv 2 (by norm_num)).symm.continuous)).union
        (hS.image (normalRescaleContinuousLinearEquiv 3 (by norm_num)).symm.continuous))

theorem reflectedLp_zero_ae_outside (order : ℕ) {S : Set CoordinatePlane} (f : PlaneL2)
    (hz : ∀ᵐ x ∂volume, x ∉ S → (f : CoordinatePlane → ℝ) x = 0) :
    ∀ᵐ x ∂volume, x ∉ reflectedSupport S →
      (reflectedLp order f : CoordinatePlane → ℝ) x = 0 := by
  have h1 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 1) (by norm_num)) hz
  have h2 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 2) (by norm_num)) hz
  have h3 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 3) (by norm_num)) hz
  filter_upwards [reflectedLp_coe_ae order f, hz, h1, h2, h3]
    with x he hx hx1 hx2 hx3 hnot
  rw [he]
  have hnot0 : x ∉ S := fun hs ↦ hnot (Or.inl (Or.inl (Or.inl hs)))
  have hnot1 : normalRescale 1 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inl; apply Or.inl; apply Or.inr
    refine ⟨normalRescale 1 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm_apply_apply x
  have hnot2 : normalRescale 2 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inl; apply Or.inr
    refine ⟨normalRescale 2 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 2 (by norm_num)).symm_apply_apply x
  have hnot3 : normalRescale 3 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inr
    refine ⟨normalRescale 3 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 3 (by norm_num)).symm_apply_apply x
  have hz0 := hx hnot0
  have hz1 := hx1 hnot1
  have hz2 := hx2 hnot2
  have hz3 := hx3 hnot3
  by_cases hxu : 0 ≤ x 0
  · simp [reflectedJetExtension, hxu, hz0]
  · simp [reflectedJetExtension, reflectedLowerJet, hxu, hz1, hz2, hz3]

/-- If the input class is carried by the physical half-plane, reflection cannot decrease its
`L²` norm because it retains that entire half-plane unchanged. -/
theorem norm_le_reflectedLp_of_ae_zero_outside_upper (order : ℕ) (f : PlaneL2)
    (hz : ∀ᵐ x ∂volume, x ∉ upperHalfPlane → (f : CoordinatePlane → ℝ) x = 0) :
    ‖f‖ ≤ ‖reflectedLp order f‖ := by
  have hind : (f : CoordinatePlane → ℝ) =ᵐ[volume]
      upperHalfPlane.indicator (f : CoordinatePlane → ℝ) := by
    filter_upwards [hz] with x hx
    by_cases hxu : x ∈ upperHalfPlane
    · rw [indicator_of_mem hxu]
    · rw [indicator_of_notMem hxu, hx hxu]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hind,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top (reflectedLp order f))
  calc
    eLpNorm (f : CoordinatePlane → ℝ) 2 (volume.restrict upperHalfPlane) =
        eLpNorm (reflectedLp order f : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane,
        ae_restrict_of_ae (reflectedLp_coe_ae order f)] with x hx he
      rw [he, reflectedJetExtension_of_mem_upper order _ hx]
    _ ≤ eLpNorm (reflectedLp order f : CoordinatePlane → ℝ) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self

end SteklovLean.HalfSpaceW22LpExtensionOperator

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceW22LpExtensionOperator.reflectedLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22LpExtensionOperator.reflectedLp

/-- info: 'SteklovLean.HalfSpaceW22LpExtensionOperator.eLpNorm_reflectedLp_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22LpExtensionOperator.eLpNorm_reflectedLp_le_upper

/-- info: 'SteklovLean.HalfSpaceW22LpExtensionOperator.norm_reflectedLp_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22LpExtensionOperator.norm_reflectedLp_le_upper

/-- info: 'SteklovLean.HalfSpaceW22LpExtensionOperator.norm_reflectedLp_sq_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22LpExtensionOperator.norm_reflectedLp_sq_le_upper

end AxiomCheck
