module

public import SteklovLean.RegularEndAsymptoticJetBounds

@[expose] public section

/-! # Original physical flux compared with the six asymptotic coefficients
Remainder hypotheses refer to the original functions and covectors on the
original end. Their existence and per-cut integrability are not inferred
from membership in the full weak harmonic space by this module.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndAsymptoticFlux
open ImmersionCoordinates RegularEndCompactCore RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve RegularEndSectionLength RegularEndRadialFlux RegularEndPolarFlux
open RegularEndAsymptoticHead RegularEndAsymptoticJetBounds RegularEndFluxMetricError EndAsymptoticData

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The stated remainder bounds on the actual section values and covectors. -/
def SectionRemainderBound (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (c : OneEndData) (E : ℝ) (u : M → ℝ) (du : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) : Prop :=
  let p := circlePoint D hRr hr θ
  RemainderBound c E r θ (u p) (du p (radialTangent D (circleBase hRr hr θ)))
    (du p (angularTangent D (circleBase hRr hr θ)))

/-- The original radial and angular products satisfy the required growth
bounds whenever the actual value and derivative expansions hold. -/
theorem section_wronskian_bounds (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hlog : 1 ≤ Real.log r)
    (c d : OneEndData) {Eᵤ Eᵥ : ℝ} (hEᵤ : 0 ≤ Eᵤ) (hEᵥ : 0 ≤ Eᵥ)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ)
    (hu : SectionRemainderBound D hRr hr c Eᵤ u du θ)
    (hv : SectionRemainderBound D hRr hr d Eᵥ v dv θ) :
    |radialWronskian D hRr hr u v du dv θ| ≤
        4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) * Real.log r ∧
      |angularWronskian D hRr hr u v du dv θ| ≤
        2 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) * r ^ 2 :=
  wronskian_bounds c d hEᵤ hEᵥ hr.le hlog hu hv

/-- The actual radial density differs from its six displayed terms by a
uniform error of order `r⁻¹`. -/
theorem section_radial_error (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hlog : 1 ≤ Real.log r)
    (c d : OneEndData) {Eᵤ Eᵥ : ℝ} (hEᵤ : 0 ≤ Eᵤ) (hEᵥ : 0 ≤ Eᵥ)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ)
    (hu : SectionRemainderBound D hRr hr c Eᵤ u du θ)
    (hv : SectionRemainderBound D hRr hr d Eᵥ v dv θ) :
    |r * radialWronskian D hRr hr u v du dv θ -
      r * (value d r θ * radial c r θ - value c r θ * radial d r θ)| ≤
      4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) / r :=
  radial_remainder_error c d hEᵤ hEᵥ hr.le hlog hu hv

/-- A numerical error bound with constants fixed by the original end and the
supplied expansion data. -/
def fluxErrorBound (D : ExteriorRegularGraphEnd F) (c d : OneEndData) (Eᵤ Eᵥ r : ℝ) : ℝ :=
  let Cu := coefficientSize c + Eᵤ
  let Cv := coefficientSize d + Eᵥ
  (radialErrorConstant D * (4 * Cu * Cv) * (Real.log r / r) +
    angularErrorConstant D * (2 * Cu * Cv) / r + 4 * Cu * Cv / r) * (2 * Real.pi)

theorem tendsto_fluxErrorBound (D : ExteriorRegularGraphEnd F) (c d : OneEndData) (Eᵤ Eᵥ : ℝ) :
    Tendsto (fluxErrorBound D c d Eᵤ Eᵥ) atTop (𝓝 0) := by
  change Tendsto (fun r ↦ fluxErrorBound D c d Eᵤ Eᵥ r) atTop (𝓝 0)
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₁ : Tendsto (fun r : ℝ ↦ angularErrorConstant D *
      (2 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ)) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun r : ℝ ↦ 4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) / r)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [fluxErrorBound, mul_zero, zero_mul, zero_add] using
    (((hlog.const_mul (radialErrorConstant D *
      (4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ)))).add h₁).add h₂).mul_const (2 * Real.pi)

/-- Integrating the actual radial density gives the displayed coefficient
form up to a controlled remainder. -/
theorem integral_radial_error (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hlog : 1 ≤ Real.log r)
    (c d : OneEndData) {Eᵤ Eᵥ : ℝ} (hEᵤ : 0 ≤ Eᵤ) (hEᵥ : 0 ≤ Eᵥ)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hu : ∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr c Eᵤ u du θ)
    (hv : ∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr d Eᵥ v dv θ)
    (hi : IntervalIntegrable (fun θ ↦ r * radialWronskian D hRr hr u v du dv θ) volume 0 (2 * Real.pi)) :
    |(∫ θ in (0 : ℝ)..2 * Real.pi, r * radialWronskian D hRr hr u v du dv θ) - omega c d| ≤
      (4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) / r) * (2 * Real.pi) := by
  have hhead : IntervalIntegrable (fun θ ↦
      r * (value d r θ * radial c r θ - value c r θ * radial d r θ)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold value radial growing decaying
    fun_prop
  rw [← integral_radial_heads c d (zero_lt_one.trans hr), ← intervalIntegral.integral_sub hi hhead]
  have hb (θ : ℝ) (hθ : θ ∈ Ι 0 (2 * Real.pi)) :
      ‖r * radialWronskian D hRr hr u v du dv θ -
        r * (value d r θ * radial c r θ - value c r θ * radial d r θ)‖ ≤
      4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ) / r := by
    exact section_radial_error D hRr hr hlog c d hEᵤ hEᵥ u v du dv θ (hu θ hθ) (hv θ hθ)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

variable [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- A quantitative comparison between the unchanged original physical flux
and the paper's six-coefficient expression. Integrability for subtraction is
explicit; the function growth bounds are derived from the stated expansions. -/
theorem integral_flux_error (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hfar : 2 * D.R < r) (hlog : 1 ≤ Real.log r)
    (c d : OneEndData) {Eᵤ Eᵥ : ℝ} (hEᵤ : 0 ≤ Eᵤ) (hEᵥ : 0 ≤ Eᵥ)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hu : ∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr c Eᵤ u du θ)
    (hv : ∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr d Eᵥ v dv θ)
    (hpolar : IntervalIntegrable (polarFluxDensity D hRr hr u v du dv) volume 0 (2 * Real.pi))
    (hradial : IntervalIntegrable (fun θ ↦ r * radialWronskian D hRr hr u v du dv θ) volume 0 (2 * Real.pi)) :
    |(∫ p, fluxDensity D u v du dv p ∂lengthMeasure D hRr hr) - omega c d| ≤
      fluxErrorBound D c d Eᵤ Eᵥ r := by
  have hwr (θ : ℝ) (hθ : θ ∈ Ι 0 (2 * Real.pi)) :=
    section_wronskian_bounds D hRr hr hlog c d hEᵤ hEᵥ u v du dv θ (hu θ hθ) (hv θ hθ)
  have hm := integral_error_le_log_div D hRr hr hfar u v du dv 0
    (4 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ))
    (2 * (coefficientSize c + Eᵤ) * (coefficientSize d + Eᵥ))
    (by simpa only [zero_add] using fun θ hθ ↦ (hwr θ hθ).1)
    (by simpa only [zero_add] using fun θ hθ ↦ (hwr θ hθ).2)
    (by simpa only [zero_add] using hpolar) (by simpa only [zero_add] using hradial)
  have hh := integral_radial_error D hRr hr hlog c d hEᵤ hEᵥ u v du dv hu hv hradial
  simp only [zero_add] at hm
  have ht := abs_add_le
    ((∫ p, fluxDensity D u v du dv p ∂lengthMeasure D hRr hr) -
      ∫ θ in (0 : ℝ)..2 * Real.pi, r * radialWronskian D hRr hr u v du dv θ)
    ((∫ θ in (0 : ℝ)..2 * Real.pi, r * radialWronskian D hRr hr u v du dv θ) - omega c d)
  rw [sub_add_sub_cancel] at ht
  unfold fluxErrorBound
  nlinarith

end SteklovLean.RegularEndAsymptoticFlux

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.SectionRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.SectionRemainderBound

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.section_wronskian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.section_wronskian_bounds

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.section_radial_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.section_radial_error

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.fluxErrorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.fluxErrorBound

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.tendsto_fluxErrorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.tendsto_fluxErrorBound

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.integral_radial_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.integral_radial_error

/-- info: 'SteklovLean.RegularEndAsymptoticFlux.integral_flux_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFlux.integral_flux_error
