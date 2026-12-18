module

public import SteklovLean.HalfSpaceFractionalTraceLimits
public import SteklovLean.HalfSpaceBoundaryLimits

@[expose] public section

/-!
# Actual L² periodization of a boundary line

The circle parameter chooses the same fundamental interval and tangential
affine coordinate as the smooth boundary Fourier reading. Its pushforward
normalized Haar measure is dominated by (2*pi*scale)⁻¹ times Lebesgue measure.
This constructs a bounded linear map on actual real L² classes, respecting
arbitrary almost-everywhere representatives.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ENNReal

namespace SteklovLean.BoundaryLinePeriodization

open BoundaryRealL2

abbrev LineL2 := Lp ℝ 2 (volume : Measure ℝ)

/-- The angular representative in the fundamental interval (0,2π]. -/
def angle (θ : AddCircle (2 * Real.pi)) : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 θ).1

theorem angle_measurePreserving : MeasurePreserving angle volume
    (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  change MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) 0) volume _
  simpa only [zero_add] using
    (measurePreserving_subtype_coe (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 2 * Real.pi))).comp
      (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := 0))

def parameter (scale : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  scale * (angle θ - Real.pi)

theorem parameter_measurable (scale : ℝ) : Measurable (parameter scale) :=
  (angle_measurePreserving.measurable.sub_const Real.pi).const_mul scale

private theorem haar_eq_scaled_volume : CircleMeasure =
    ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure (AddCircle (2 * Real.pi))) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0),
    ENNReal.ofReal_one, one_smul]

private theorem map_affine {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (fun t : ℝ ↦ scale * (t - Real.pi)) volume =
      ENNReal.ofReal scale⁻¹ • volume := by
  have hcomp : (fun t : ℝ ↦ scale * (t - Real.pi)) = (fun t ↦ scale * t) ∘
      (fun t ↦ t + -Real.pi) := by rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
    Real.map_volume_mul_left hscale.ne', abs_of_pos (inv_pos.mpr hscale)]

/-- The exact normalized-Haar and affine factor controls the pushforward
of the actual circle-to-line parameter. -/
theorem map_parameter_le {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (parameter scale) CircleMeasure ≤
      ENNReal.ofReal ((2 * Real.pi * scale)⁻¹) • (volume : Measure ℝ) := by
  rw [haar_eq_scaled_volume, Measure.map_smul]
  rotate_left
  · exact (parameter_measurable scale).aemeasurable
  have hcomp : parameter scale = (fun t : ℝ ↦ scale * (t - Real.pi)) ∘ angle := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) angle_measurePreserving.measurable,
    angle_measurePreserving.map_eq]
  calc
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) •
        Measure.map (fun t : ℝ ↦ scale * (t - Real.pi)) volume :=
      _root_.smul_le_smul_left _
        (Measure.map_mono (f := fun t : ℝ ↦ scale * (t - Real.pi))
          Measure.restrict_le_self (by fun_prop))
    _ = _ := by
      rw [map_affine hscale, smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_rev]
      congr 2
      ring

public theorem parameter_measurePreserving (scale : ℝ) :
    MeasurePreserving (parameter scale) CircleMeasure (Measure.map (parameter scale) CircleMeasure) :=
  ⟨parameter_measurable scale, rfl⟩

/-- The actual parameter carries every line-null exceptional set to a
circle-null exceptional set, with the already derived measure comparison. -/
theorem parameter_quasiMeasurePreserving {scale : ℝ} (hscale : 0 < scale) :
    QuasiMeasurePreserving (parameter scale) CircleMeasure (volume : Measure ℝ) :=
  ⟨parameter_measurable scale, Measure.absolutelyContinuous_of_le_smul (map_parameter_le hscale)⟩

/-- Periodization is defined on L² classes, not on chosen pointwise boundary values. -/
def periodize {scale : ℝ} (hscale : 0 < scale) : LineL2 →L[ℝ] CircleL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (parameter scale) (parameter_measurePreserving scale)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (map_parameter_le hscale))

/-- Any real representative of a line L² class gives the same actual
circle representative almost everywhere. -/
theorem periodize_coe_ae {scale : ℝ} (hscale : 0 < scale) (v : LineL2)
    {q : ℝ → ℝ} (hv : (v : ℝ → ℝ) =ᵐ[volume] q) :
    (periodize hscale v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      q ∘ parameter scale := by
  have hp := parameter_measurePreserving scale
  have hdom := map_parameter_le hscale
  have hfirst := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hdom v
  have hsecond := (Measure.absolutelyContinuous_of_le_smul hdom).ae_eq hv
  exact (Lp.coeFn_compMeasurePreserving _ hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (hfirst.trans hsecond))

/-- Local almost-everywhere equality survives the actual periodization.
No measurability assumption on the set of agreement is needed. -/
theorem periodize_ae_eq_on {scale : ℝ} (hscale : 0 < scale) (v w : LineL2) {U : Set ℝ}
    (h : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ U → (v : ℝ → ℝ) t = (w : ℝ → ℝ) t) :
    ∀ᵐ θ ∂CircleMeasure, parameter scale θ ∈ U →
      (periodize hscale v : AddCircle (2 * Real.pi) → ℝ) θ =
        (periodize hscale w : AddCircle (2 * Real.pi) → ℝ) θ := by
  filter_upwards [QuasiMeasurePreserving.ae (parameter_quasiMeasurePreserving hscale) h,
    periodize_coe_ae hscale v .rfl, periodize_coe_ae hscale w .rfl] with θ hθ hv hw hθU
  exact hv.trans ((hθ hθU).trans hw.symm)

theorem norm_periodize_le {scale : ℝ} (hscale : 0 < scale) (v : LineL2) :
    ‖periodize hscale v‖ ≤ ((2 * Real.pi * scale)⁻¹) ^ (1 / (2 : ℝ)) * ‖v‖ := by
  change ‖Lp.compMeasurePreserving _ _ (Lp.LpToLpOfMeasureLeSMul _ _ v)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  have H := (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (map_parameter_le hscale) :
    LineL2 →L[ℝ] Lp ℝ 2 (Measure.map (parameter scale) CircleMeasure)).le_of_opNorm_le
      (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top (map_parameter_le hscale)) v
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi * scale)⁻¹),
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using H

/-- info: 'SteklovLean.BoundaryLinePeriodization.angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms angle

/-- info: 'SteklovLean.BoundaryLinePeriodization.angle_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms angle_measurePreserving

/-- info: 'SteklovLean.BoundaryLinePeriodization.parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameter

/-- info: 'SteklovLean.BoundaryLinePeriodization.parameter_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameter_measurable

/-- info: 'SteklovLean.BoundaryLinePeriodization.map_parameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_parameter_le

/-- info: 'SteklovLean.BoundaryLinePeriodization.periodize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodize

/-- info: 'SteklovLean.BoundaryLinePeriodization.periodize_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodize_coe_ae

/-- info: 'SteklovLean.BoundaryLinePeriodization.norm_periodize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_periodize_le

/-- info: 'SteklovLean.BoundaryLinePeriodization.parameter_quasiMeasurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parameter_quasiMeasurePreserving

/-- info: 'SteklovLean.BoundaryLinePeriodization.periodize_ae_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodize_ae_eq_on

end SteklovLean.BoundaryLinePeriodization
