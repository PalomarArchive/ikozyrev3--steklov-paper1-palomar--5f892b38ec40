module

public import SteklovLean.RegularEndPolarFlux

@[expose] public section

/-! # Continuity of the original physical flux coefficients
Only the original exterior C2 height is used. No globally regular extension
of that height, measurability of arbitrary weak representatives, or
integrability of a completed flux is presumed.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.RegularEndFluxCoefficientContinuity
open ImmersionCoordinates RegularEndCompactCore RegularEndGraph RegularEndPolarFlux

/-- Local C1 regularity along the actual circle gives continuous scalar
values and ordinary Cartesian derivatives along that circle. -/
theorem continuous_value_fderiv_circle {f : WithLp 2 (ℝ × ℝ) → ℝ} {r : ℝ}
    (hf : ∀ θ, ContDiffAt ℝ 1 f (polarBase r θ)) :
    Continuous (fun θ ↦ f (polarBase r θ)) ∧
      Continuous (fun θ ↦ fderiv ℝ f (polarBase r θ)) := by
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro θ
  · exact (hf θ).continuousAt.comp (continuous_polarBase r).continuousAt
  · exact ((hf θ).continuousAt_fderiv one_ne_zero).comp (continuous_polarBase r).continuousAt

private theorem continuous_coefficients_of_reading {r : ℝ} (hr : 0 < r)
    {f' : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} (hf' : Continuous f') :
    Continuous (fun θ ↦ radialCoefficient (f' θ) r θ) ∧
      Continuous (fun θ ↦ angularCoefficient (f' θ) r θ) := by
  have hrad : Continuous (fun θ ↦ f' θ (polarRadial θ)) :=
    hf'.clm_apply (by unfold polarRadial; fun_prop)
  have hang : Continuous (fun θ ↦ f' θ (polarAngular r θ)) :=
    hf'.clm_apply (by unfold polarAngular; fun_prop)
  have hdet : Continuous (fun θ ↦ polarGraphMetricDet (f' θ) r θ) := by
    have hc : Continuous (fun θ ↦ r ^ 2 * (1 + (f' θ (polarRadial θ)) ^ 2) +
        (f' θ (polarAngular r θ)) ^ 2) :=
      (continuous_const.mul (continuous_const.add (hrad.pow 2))).add (hang.pow 2)
    exact hc.congr fun θ ↦ (graphPullbackMetric_polar_det (f' θ) r θ).symm
  have hpos (θ : ℝ) : Real.sqrt (polarGraphMetricDet (f' θ) r θ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (polarGraphMetricDet_pos (f' θ) hr θ))
  exact ⟨(continuous_const.add (hang.pow 2)).div hdet.sqrt hpos,
    (hrad.mul hang).neg.div hdet.sqrt hpos⟩

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

theorem continuous_height_fderiv (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 0 < r) :
    Continuous (fun θ ↦ fderiv ℝ D.f (polarBase r θ)) := by
  apply (continuous_value_fderiv_circle (f := D.f) (r := r) ?_).2
  intro θ
  have hx : D.R < ‖polarBase r θ‖ := by rwa [norm_polarBase r θ hr]
  exact (D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).of_le
    (by norm_num)

/-- Both coefficients of the actual conormal times physical angular length
are continuous, derived from the original exterior-only height data. -/
theorem continuous_coefficients (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 0 < r) :
    Continuous (fun θ ↦ radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ) ∧
      Continuous (fun θ ↦ angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ) :=
  continuous_coefficients_of_reading hr (continuous_height_fderiv D hRr hr)

end SteklovLean.RegularEndFluxCoefficientContinuity

/-- info: 'SteklovLean.RegularEndFluxCoefficientContinuity.continuous_value_fderiv_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxCoefficientContinuity.continuous_value_fderiv_circle

/-- info: 'SteklovLean.RegularEndFluxCoefficientContinuity.continuous_height_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxCoefficientContinuity.continuous_height_fderiv

/-- info: 'SteklovLean.RegularEndFluxCoefficientContinuity.continuous_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxCoefficientContinuity.continuous_coefficients
