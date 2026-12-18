module

public import SteklovLean.BoundaryHalfEnergyPeriodization

@[expose] public section

/-!
# The actual inverse boundary angle and its measure

The covering map t ↦ (t / scale + π : AddCircle (2π)) is inverse to the
existing parameter on its true fundamental interval. Its restricted
pushforward measure has the exact normalized-Haar factor 2π scale.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace SteklovLean.BoundaryInverseParameter

open BoundaryLinePeriodization BoundaryRealL2

/-- The actual angle corresponding to a real boundary parameter. -/
def angleParameter (scale t : ℝ) : AddCircle (2 * Real.pi) :=
  ((t / scale + Real.pi : ℝ) : AddCircle (2 * Real.pi))

theorem angleParameter_measurable (scale : ℝ) : Measurable (angleParameter scale) :=
  (AddCircle.measurePreserving_mk (2 * Real.pi) 0).measurable.comp (by fun_prop)

/-- Quotient distance is controlled by the genuine affine lift. -/
theorem angleParameter_lipschitz (scale : ℝ) :
    LipschitzWith ‖scale⁻¹‖₊ (angleParameter scale) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  change ‖((x / scale + Real.pi : ℝ) : AddCircle (2 * Real.pi)) -
    ((y / scale + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ≤ _
  rw [← AddCircle.coe_sub]
  calc
    _ ≤ ‖x / scale + Real.pi - (y / scale + Real.pi)‖ := QuotientAddGroup.norm_mk_le_norm
    _ = _ := by
      rw [show x / scale + Real.pi - (y / scale + Real.pi) = (x - y) * scale⁻¹ by ring, norm_mul]
      simp only [coe_nnnorm, dist_eq_norm]
      ring

theorem angleParameter_parameter {scale : ℝ} (hscale : 0 < scale)
    (θ : AddCircle (2 * Real.pi)) : angleParameter scale (parameter scale θ) = θ := by
  have he : scale * (angle θ - Real.pi) / scale + Real.pi = angle θ := by
    field_simp
    ring
  change ((scale * (angle θ - Real.pi) / scale + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = θ
  rw [he]
  exact AddCircle.coe_equivIoc

private theorem affine_preimage_window {scale : ℝ} (hscale : 0 < scale) :
    (fun t : ℝ ↦ t / scale + Real.pi) ⁻¹' Ioc (0 : ℝ) (2 * Real.pi) =
      Ioc (-scale * Real.pi) (scale * Real.pi) := by
  ext t
  change (0 < t / scale + Real.pi ∧ t / scale + Real.pi ≤ 2 * Real.pi) ↔ _
  rw [show (0 < t / scale + Real.pi) ↔ -Real.pi < t / scale by constructor <;> intro h <;> linarith,
    show (t / scale + Real.pi ≤ 2 * Real.pi) ↔ t / scale ≤ Real.pi by constructor <;> intro h <;> linarith,
    lt_div_iff₀ hscale, div_le_iff₀ hscale]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

/-- The reverse reading is exact on the actual half-open fundamental window. -/
theorem parameter_angleParameter {scale : ℝ} (hscale : 0 < scale) {t : ℝ}
    (ht : t ∈ Ioc (-scale * Real.pi) (scale * Real.pi)) :
    parameter scale (angleParameter scale t) = t := by
  have hr : t / scale + Real.pi ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
    simpa only [zero_add, ← affine_preimage_window hscale, mem_preimage] using ht
  unfold parameter angle angleParameter
  rw [AddCircle.equivIoc_coe_of_mem hr]
  field_simp
  ring

private theorem map_affine {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (fun t : ℝ ↦ t / scale + Real.pi) volume = ENNReal.ofReal scale • volume := by
  have he : (fun t : ℝ ↦ t / scale + Real.pi) =
      (fun t : ℝ ↦ t + Real.pi) ∘ (fun t : ℝ ↦ scale⁻¹ * t) := by
    funext t
    simp only [comp_apply, div_eq_mul_inv, mul_comm]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (inv_ne_zero hscale.ne'),
    Measure.map_smul _ (by fun_prop : AEMeasurable (fun t : ℝ ↦ t + Real.pi) volume),
    map_add_right_eq_self, inv_inv, abs_of_pos hscale]

/-- The exact window pushforward uses normalized Haar measure. Endpoints
are handled by the atom-free Lebesgue restriction identity. -/
theorem map_angleParameter_window {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (angleParameter scale) (volume.restrict (Icc (-scale * Real.pi) (scale * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi * scale) • CircleMeasure := by
  have hreal : Measure.map (fun t : ℝ ↦ t / scale + Real.pi)
      (volume.restrict (Ioc (-scale * Real.pi) (scale * Real.pi))) =
        ENNReal.ofReal scale • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [← affine_preimage_window hscale, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      map_affine hscale, Measure.restrict_smul]
  have he : angleParameter scale = ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘
      (fun t : ℝ ↦ t / scale + Real.pi) := rfl
  rw [← restrict_Ioc_eq_restrict_Icc, he,
    ← Measure.map_map (AddCircle.measurePreserving_mk (2 * Real.pi) 0).measurable (by fun_prop),
    hreal, Measure.map_smul _ (AddCircle.measurePreserving_mk (2 * Real.pi) 0).measurable.aemeasurable]
  have hcircle : Measure.map ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) = volume := by
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  rw [hcircle, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ← ENNReal.ofReal_mul hscale.le]
  congr 2
  ring

/-- Any set in the true window inherits the finite pushforward bound. -/
theorem map_angleParameter_le {scale : ℝ} (hscale : 0 < scale) {K : Set ℝ}
    (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi)) :
    Measure.map (angleParameter scale) (volume.restrict K) ≤
      ENNReal.ofReal (2 * Real.pi * scale) • CircleMeasure := by
  rw [← map_angleParameter_window hscale]
  exact Measure.map_mono (Measure.restrict_mono hKI le_rfl) (angleParameter_measurable scale)

/-- Circle-null exceptional representatives pull back to null sets on K. -/
theorem angleParameter_quasiMeasurePreserving {scale : ℝ} (hscale : 0 < scale) {K : Set ℝ}
    (hKI : K ⊆ Icc (-scale * Real.pi) (scale * Real.pi)) :
    Measure.QuasiMeasurePreserving (angleParameter scale) (volume.restrict K) CircleMeasure :=
  ⟨angleParameter_measurable scale, Measure.absolutelyContinuous_of_le_smul (map_angleParameter_le hscale hKI)⟩

/-- A compact real set fits strictly inside a geometrically chosen window. -/
theorem exists_scale_for_compact {K : Set ℝ} (hK : IsCompact K) :
    ∃ scale : ℝ, 0 < scale ∧ K ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let scale : ℝ := (R + 1) / Real.pi
  have hs : 0 < scale := div_pos (by linarith) Real.pi_pos
  have he : scale * Real.pi = R + 1 := div_mul_cancel₀ _ Real.pi_ne_zero
  refine ⟨scale, hs, fun x hx ↦ ?_⟩
  have H := abs_le.mp (show |x| ≤ R by simpa only [Real.norm_eq_abs] using hbound x hx)
  change -scale * Real.pi < x ∧ x < scale * Real.pi
  constructor <;> nlinarith [H.1, H.2]

end SteklovLean.BoundaryInverseParameter

section AxiomCheck

/-- info: 'SteklovLean.BoundaryInverseParameter.angleParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.angleParameter

/-- info: 'SteklovLean.BoundaryInverseParameter.angleParameter_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.angleParameter_measurable

/-- info: 'SteklovLean.BoundaryInverseParameter.angleParameter_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.angleParameter_lipschitz

/-- info: 'SteklovLean.BoundaryInverseParameter.angleParameter_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.angleParameter_parameter

/-- info: 'SteklovLean.BoundaryInverseParameter.parameter_angleParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.parameter_angleParameter

/-- info: 'SteklovLean.BoundaryInverseParameter.map_angleParameter_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.map_angleParameter_window

/-- info: 'SteklovLean.BoundaryInverseParameter.map_angleParameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.map_angleParameter_le

/-- info: 'SteklovLean.BoundaryInverseParameter.angleParameter_quasiMeasurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.angleParameter_quasiMeasurePreserving

/-- info: 'SteklovLean.BoundaryInverseParameter.exists_scale_for_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryInverseParameter.exists_scale_for_compact

end AxiomCheck
