module

public import SteklovLean.RegularEndClassicalPullback
public import SteklovLean.RegularEndFluxCoefficientContinuity

@[expose] public section

/-! # Integrability of the actual flux of C1 functions on the original end
The covectors are the functions' actual manifold derivatives. Continuity and
integrability are derived from local source regularity, not supplied as
independent flux hypotheses. No regularity of arbitrary weak representatives
is claimed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndClassicalFlux
open ImmersionCoordinates RegularEndCompactCore RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve RegularEndGraph RegularEndPolarFlux RegularEndClassicalPullback
open RegularEndFluxCoefficientContinuity

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The scalar and both actual directional derivative readings are continuous
on each original circle, by C1 regularity on the original end. -/
theorem continuous_readings (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    Continuous (fun θ ↦ u (circlePoint D hRr hr θ)) ∧
      Continuous (fun θ ↦ mvfderiv I u (circlePoint D hRr hr θ)
        (radialTangent D (circleBase hRr hr θ))) ∧
      Continuous (fun θ ↦ mvfderiv I u (circlePoint D hRr hr θ)
        (angularTangent D (circleBase hRr hr θ))) := by
  have hf := continuous_value_fderiv_circle fun θ ↦ contDiffAt_pullback D hu (circleBase hRr hr θ)
  have hrad : Continuous (fun θ ↦ fderiv ℝ (pullback D u) (polarBase r θ) (polarRadial θ)) :=
    hf.2.clm_apply (by unfold polarRadial; fun_prop)
  have hang : Continuous (fun θ ↦ fderiv ℝ (pullback D u) (polarBase r θ) (polarAngular r θ)) :=
    hf.2.clm_apply (by unfold polarAngular; fun_prop)
  exact ⟨hf.1.congr fun θ ↦ pullback_chart D u (circleBase hRr hr θ),
    hrad.congr fun θ ↦ (radial_reading D hu hRr hr θ).symm,
    hang.congr fun θ ↦ (angular_reading D hu hRr hr θ).symm⟩

theorem continuous_wronskians (D : ExteriorRegularGraphEnd F) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    Continuous (radialWronskian D hRr hr u v (mvfderiv I u) (mvfderiv I v)) ∧
      Continuous (angularWronskian D hRr hr u v (mvfderiv I u) (mvfderiv I v)) := by
  have hU := continuous_readings D hu hRr hr
  have hV := continuous_readings D hv hRr hr
  exact ⟨(hV.1.mul hU.2.1).sub (hU.1.mul hV.2.1),
    (hV.1.mul hU.2.2).sub (hU.1.mul hV.2.2)⟩

theorem continuous_polarFluxDensity (D : ExteriorRegularGraphEnd F) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    Continuous (polarFluxDensity D hRr hr u v (mvfderiv I u) (mvfderiv I v)) := by
  have hc := continuous_coefficients D hRr (zero_lt_one.trans hr)
  have hw := continuous_wronskians D hu hv hRr hr
  exact (hc.1.mul hw.1).add (hc.2.mul hw.2)

/-- Both interval-integrability hypotheses of the asymptotic flux estimate
are consequences of source C1 regularity for the actual differential. -/
theorem intervalIntegrable_flux (D : ExteriorRegularGraphEnd F) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    {r : ℝ} (hRr : D.R < r) (hr : 1 < r) (a b : ℝ) :
    IntervalIntegrable (polarFluxDensity D hRr hr u v (mvfderiv I u) (mvfderiv I v)) volume a b ∧
      IntervalIntegrable (fun θ ↦ r * radialWronskian D hRr hr u v (mvfderiv I u) (mvfderiv I v) θ)
        volume a b :=
  ⟨(continuous_polarFluxDensity D hu hv hRr hr).intervalIntegrable a b,
    (continuous_const.mul (continuous_wronskians D hu hv hRr hr).1).intervalIntegrable a b⟩

variable [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The actual conormal flux is integrable for the original physical length
measure, with no independently assumed measurability of that flux. -/
theorem integrable_physical_flux (D : ExteriorRegularGraphEnd F) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    Integrable (RegularEndRadialFlux.fluxDensity D u v (mvfderiv I u) (mvfderiv I v))
      (RegularEndSectionLength.lengthMeasure D hRr hr) := by
  rw [RegularEndSectionLength.integrable_lengthMeasure_iff]
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      RegularEndSectionLength.speedCircle D hRr hr θ •
        RegularEndRadialFlux.fluxDensity D u v (mvfderiv I u) (mvfderiv I v)
          (RegularEndSectionCircle.sectionCircle D hRr hr θ)) := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun θ : ℝ ↦ RegularEndSectionLength.speedCircle D hRr hr
      (θ : AddCircle (2 * Real.pi)) •
        RegularEndRadialFlux.fluxDensity D u v (mvfderiv I u) (mvfderiv I v)
          (RegularEndSectionCircle.sectionCircle D hRr hr (θ : AddCircle (2 * Real.pi))))
    have he (θ : ℝ) : RegularEndSectionLength.speedCircle D hRr hr
        (θ : AddCircle (2 * Real.pi)) •
          RegularEndRadialFlux.fluxDensity D u v (mvfderiv I u) (mvfderiv I v)
            (RegularEndSectionCircle.sectionCircle D hRr hr (θ : AddCircle (2 * Real.pi))) =
        polarFluxDensity D hRr hr u v (mvfderiv I u) (mvfderiv I v) θ := by
      rw [RegularEndSectionLength.speedCircle_coe, RegularEndSectionCircle.sectionCircle_coe,
        smul_eq_mul, sectionSpeed_mul_fluxDensity]
    simp_rw [he]
    exact continuous_polarFluxDensity D hu hv hRr hr
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SteklovLean.RegularEndClassicalFlux

/-- info: 'SteklovLean.RegularEndClassicalFlux.continuous_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalFlux.continuous_readings

/-- info: 'SteklovLean.RegularEndClassicalFlux.continuous_wronskians' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalFlux.continuous_wronskians

/-- info: 'SteklovLean.RegularEndClassicalFlux.continuous_polarFluxDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalFlux.continuous_polarFluxDensity

/-- info: 'SteklovLean.RegularEndClassicalFlux.intervalIntegrable_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalFlux.intervalIntegrable_flux

/-- info: 'SteklovLean.RegularEndClassicalFlux.integrable_physical_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalFlux.integrable_physical_flux
