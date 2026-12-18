module

public import SteklovLean.RegularEndFluxCoefficientBounds
public import SteklovLean.RegularEndResidualDerivative

@[expose] public section

/-! # Metric error in the original physical cut flux
The coefficients and their bounds are derived from the original end data.
Function/covector growth and any integrability needed to subtract integrals
remain explicit until supplied by the harmonic asymptotic theory.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndFluxMetricError
open ImmersionCoordinates RegularEndCompactCore RegularEndGraph RegularEndPolarFlux
open RegularEndResidualDerivative RegularEndSectionLength RegularEndRadialFlux

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A fixed radial error constant made from the original end parameters. -/
def radialErrorConstant (D : ExteriorRegularGraphEnd F) : ℝ :=
  (|D.a| + heightDerivativeConstant D) ^ 2 + heightDerivativeConstant D ^ 2

/-- A fixed mixed coefficient constant made from the original end parameters. -/
def angularErrorConstant (D : ExteriorRegularGraphEnd F) : ℝ :=
  (|D.a| + heightDerivativeConstant D) * heightDerivativeConstant D

theorem errorConstants_nonneg (D : ExteriorRegularGraphEnd F) :
    0 ≤ radialErrorConstant D ∧ 0 ≤ angularErrorConstant D := by
  have := heightDerivativeConstant_nonneg D
  dsimp only [radialErrorConstant, angularErrorConstant]
  constructor <;> positivity

/-- Both conormal-length coefficient rates follow from the original end data,
without an additional hypothesis about first derivatives of the height. -/
theorem coefficient_bounds (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : 2 * D.R < r) (hr : 1 ≤ r) (θ : ℝ) :
    |radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ - r| ≤ radialErrorConstant D / r ∧
      |angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ| ≤ angularErrorConstant D / r ^ 3 := by
  have hb := polar_derivative_bounds D hRr hr θ
  have hK := heightDerivativeConstant_nonneg D
  exact RegularEndFluxCoefficientBounds.coefficient_bounds_of_derivative_bounds
    _ hr (add_nonneg (abs_nonneg _) hK) hK θ hb.2.1 hb.2.2

/-- The numerical bound for logarithmic radial and quadratic angular growth
tends to zero in the physical radius. -/
theorem tendsto_error_bound (D : ExteriorRegularGraphEnd F) (U V : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ ((radialErrorConstant D * U) * (Real.log r / r) +
      (angularErrorConstant D * V) / r) * (2 * Real.pi)) Filter.atTop (𝓝 0) := by
  have hlog : Filter.Tendsto (fun r : ℝ ↦ Real.log r / r) Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Filter.Tendsto (fun r : ℝ ↦ (angularErrorConstant D * V) / r)
      Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa using ((hlog.const_mul (radialErrorConstant D * U)).add hinv).mul_const (2 * Real.pi)

/-- The exact physical density differs from its radial term by the following
bound on the actual covector antisymmetric products. -/
theorem density_error_le (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hfar : 2 * D.R < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) :
    |polarFluxDensity D hRr hr fu fv du dv θ - r * radialWronskian D hRr hr fu fv du dv θ| ≤
      radialErrorConstant D / r * |radialWronskian D hRr hr fu fv du dv θ| +
        angularErrorConstant D / r ^ 3 * |angularWronskian D hRr hr fu fv du dv θ| := by
  obtain ⟨hA, hB⟩ := coefficient_bounds D hfar hr.le θ
  calc
    _ = |(radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ - r) *
          radialWronskian D hRr hr fu fv du dv θ +
        angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ *
          angularWronskian D hRr hr fu fv du dv θ| := by
      congr 1
      dsimp only [polarFluxDensity]
      ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hB (abs_nonneg _))

variable [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- A uniform angular bound controls the difference between the unchanged
physical flux integral and the radial model integral. Integrability needed
for subtraction is explicitly retained, not inferred from pointwise bounds. -/
theorem integral_error_le (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hfar : 2 * D.R < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (a U V : ℝ)
    (hU : ∀ θ ∈ Ι a (a + 2 * Real.pi), |radialWronskian D hRr hr fu fv du dv θ| ≤ U)
    (hV : ∀ θ ∈ Ι a (a + 2 * Real.pi), |angularWronskian D hRr hr fu fv du dv θ| ≤ V)
    (hpolar : IntervalIntegrable (polarFluxDensity D hRr hr fu fv du dv) volume a (a + 2 * Real.pi))
    (hradial : IntervalIntegrable (fun θ ↦ r * radialWronskian D hRr hr fu fv du dv θ)
      volume a (a + 2 * Real.pi)) :
    |(∫ p, fluxDensity D fu fv du dv p ∂lengthMeasure D hRr hr) -
        ∫ θ in a..a + 2 * Real.pi, r * radialWronskian D hRr hr fu fv du dv θ| ≤
      (radialErrorConstant D / r * U + angularErrorConstant D / r ^ 3 * V) * (2 * Real.pi) := by
  rw [integral_flux_eq_polar, ← intervalIntegral.integral_sub hpolar hradial]
  have hbound (θ : ℝ) (hθ : θ ∈ Ι a (a + 2 * Real.pi)) :
      ‖polarFluxDensity D hRr hr fu fv du dv θ -
        r * radialWronskian D hRr hr fu fv du dv θ‖ ≤
        radialErrorConstant D / r * U + angularErrorConstant D / r ^ 3 * V := by
    rw [Real.norm_eq_abs]
    apply (density_error_le D hRr hr hfar fu fv du dv θ).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hU θ hθ) (div_nonneg (errorConstants_nonneg D).1 (by linarith)))
      (mul_le_mul_of_nonneg_left (hV θ hθ) (div_nonneg (errorConstants_nonneg D).2 (by positivity)))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- After the leading growing radial terms have cancelled, logarithmic radial
and quadratic angular growth give the vanishing metric error required by the
paper. The growth and integrability assumptions concern the actual fields. -/
theorem integral_error_le_log_div (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hfar : 2 * D.R < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (a U V : ℝ)
    (hU : ∀ θ ∈ Ι a (a + 2 * Real.pi),
      |radialWronskian D hRr hr fu fv du dv θ| ≤ U * Real.log r)
    (hV : ∀ θ ∈ Ι a (a + 2 * Real.pi),
      |angularWronskian D hRr hr fu fv du dv θ| ≤ V * r ^ 2)
    (hpolar : IntervalIntegrable (polarFluxDensity D hRr hr fu fv du dv) volume a (a + 2 * Real.pi))
    (hradial : IntervalIntegrable (fun θ ↦ r * radialWronskian D hRr hr fu fv du dv θ)
      volume a (a + 2 * Real.pi)) :
    |(∫ p, fluxDensity D fu fv du dv p ∂lengthMeasure D hRr hr) -
        ∫ θ in a..a + 2 * Real.pi, r * radialWronskian D hRr hr fu fv du dv θ| ≤
      ((radialErrorConstant D * U) * (Real.log r / r) +
        (angularErrorConstant D * V) / r) * (2 * Real.pi) := by
  have h := integral_error_le D hRr hr hfar fu fv du dv a (U * Real.log r) (V * r ^ 2)
    hU hV hpolar hradial
  have hr₀ : r ≠ 0 := ne_of_gt (zero_lt_one.trans hr)
  convert h using 1
  field_simp

end SteklovLean.RegularEndFluxMetricError

/-- info: 'SteklovLean.RegularEndFluxMetricError.radialErrorConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.radialErrorConstant

/-- info: 'SteklovLean.RegularEndFluxMetricError.angularErrorConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.angularErrorConstant

/-- info: 'SteklovLean.RegularEndFluxMetricError.errorConstants_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.errorConstants_nonneg

/-- info: 'SteklovLean.RegularEndFluxMetricError.coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.coefficient_bounds

/-- info: 'SteklovLean.RegularEndFluxMetricError.tendsto_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.tendsto_error_bound

/-- info: 'SteklovLean.RegularEndFluxMetricError.density_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.density_error_le

/-- info: 'SteklovLean.RegularEndFluxMetricError.integral_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.integral_error_le

/-- info: 'SteklovLean.RegularEndFluxMetricError.integral_error_le_log_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFluxMetricError.integral_error_le_log_div
