module

public import SteklovLean.RegularEndFluxMetricError
public import SteklovLean.RegularEndClassicalFlux
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Vanishing limiting horizontal flux of an original regular end

Every horizontal linear coordinate of the independently framed original
immersion has integrable conormal derivative on every full physical circle.
Its flux is O(1/r), from the original residual bounds and actual graph metric.
No conformal chart, meromorphic data, harmonic expansion, or assumed flux
regularity is used. Constancy of this flux, and hence a zero period at every
radius for a minimal end, is a separate subsequent step.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndHorizontalFlux
open ImmersionCoordinates RegularEndCompactCore RegularEndClosedTail RegularEndSmoothParametrization
open RegularEndTangentFrame RegularEndSectionConormal RegularEndSectionCurve
open RegularEndSectionLength RegularEndConormalDensity RegularEndGraph RegularEndPolarFlux
open RegularEndFluxMetricError RegularEndClassicalFlux

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

private theorem horizontal_contMDiff (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (L ∘ frameBase D) :=
  L.contMDiff.comp (contMDiff_frameBase D)

/-- The derivative is that of the original physical horizontal coordinate,
read in the original end-chart tangent frame. -/
theorem mvfderiv_horizontal_tangentFrame (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (x : positiveExteriorBase D.R)
    (v : WithLp 2 (ℝ × ℝ)) :
    mvfderiv I (L ∘ frameBase D) (D.chart x : M) (tangentFrame D x v) = L v := by
  rw [mvfderiv_comp_apply _ L.differentiableAt.mdifferentiableAt
    ((contMDiff_frameBase D).mdifferentiable (by norm_num) _)]
  have hv := congrArg (fun A ↦ A v) (mvfderiv_frameBase_tangentFrame D x)
  change mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x v) = v at hv
  simp only [mvfderiv, mfderiv_eq_fderiv, L.fderiv]
  change L (mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x v)) = L v
  rw [hv]

private theorem normalized_polarBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖polarBase r θ‖⁻¹ • polarBase r θ = polarRadial θ := by
  rw [norm_polarBase r θ hr]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  ext <;> simp [polarBase, polarRadial, polarCoord_symm_apply, ne_of_gt hr]

private def density (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) : ℝ :=
  radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarRadial θ) +
    angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarAngular r θ)

private theorem continuous_density (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hRr : D.R < r) (hr : 0 < r) :
    Continuous (density D L r) := by
  have hc := RegularEndFluxCoefficientContinuity.continuous_coefficients D hRr hr
  exact (hc.1.mul (L.continuous.comp (by unfold polarRadial; fun_prop))).add
    (hc.2.mul (L.continuous.comp (by unfold polarAngular; fun_prop)))

variable [IsManifold I 2 M]

/-- The true conormal times the true section length density, for any
horizontal linear coordinate of the original framed immersion. -/
theorem sectionSpeed_mul_horizontal_conormal (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    sectionSpeed D hRr hr θ *
        mvfderiv I (L ∘ frameBase D) (circlePoint D hRr hr θ)
          (outwardConormal D (circlePoint D hRr hr θ)) =
      radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarRadial θ) +
        angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarAngular r θ) := by
  rw [sectionSpeed_mul_conormal]
  have hrad : mvfderiv I (L ∘ frameBase D) (circlePoint D hRr hr θ)
      (radialTangent D (circleBase hRr hr θ)) = L (polarRadial θ) := by
    rw [radialTangent, circlePoint, mvfderiv_horizontal_tangentFrame]
    change L (‖polarBase r θ‖⁻¹ • polarBase r θ) = _
    rw [normalized_polarBase (zero_lt_one.trans hr)]
  have hang : mvfderiv I (L ∘ frameBase D) (circlePoint D hRr hr θ)
      (angularTangent D (circleBase hRr hr θ)) = L (polarAngular r θ) := by
    rw [angularTangent, circlePoint, mvfderiv_horizontal_tangentFrame]
    change L (quarterTurn (polarBase r θ)) = _
    rw [quarterTurn_polarBase]
  rw [hrad, hang]
  unfold radialCoefficient angularCoefficient
  ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- There is no assumed integrability or measurability of the physical flux:
both follow from the original C2 immersion. -/
theorem integrable_horizontal_conormal (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    Integrable (fun p ↦ mvfderiv I (L ∘ frameBase D) p (outwardConormal D p))
      (lengthMeasure D hRr hr) := by
  have h := integrable_physical_flux D
    ((horizontal_contMDiff D L).of_le (by norm_num)).contMDiffOn
    (contMDiff_const (c := (1 : ℝ))).contMDiffOn hRr hr
  change Integrable (fun p ↦ 1 * mvfderiv I (L ∘ frameBase D) p (outwardConormal D p) -
    (L ∘ frameBase D) p * mvfderiv I (fun _ : M ↦ (1 : ℝ)) p (outwardConormal D p)) _ at h
  simpa only [mvfderiv_const, zero_apply, mul_zero, sub_zero, one_mul] using h

private theorem physical_integral_eq (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    (∫ p, mvfderiv I (L ∘ frameBase D) p (outwardConormal D p)
      ∂lengthMeasure D hRr hr) = ∫ θ in 0..2 * Real.pi, density D L r θ := by
  rw [integral_lengthMeasure_interval D hRr hr _ 0]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← sectionSpeed_eq_norm_deriv, smul_eq_mul, sectionSpeed_mul_horizontal_conormal]
  rfl

private theorem integral_radial_zero (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ) :
    (∫ θ in 0..2 * Real.pi, r * L (polarRadial θ)) = 0 := by
  simp_rw [polarRadial_eq_cos_smul_basis_add_sin_smul_basis, map_add,
    map_smul, smul_eq_mul]
  have hc : Continuous (fun θ ↦ Real.cos θ * L (polarCoordinateOrthonormalBasis 0)) :=
    Real.continuous_cos.mul continuous_const
  have hs : Continuous (fun θ ↦ Real.sin θ * L (polarCoordinateOrthonormalBasis 1)) :=
    Real.continuous_sin.mul continuous_const
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc.intervalIntegrable 0 (2 * Real.pi))
      (hs.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_cos, integral_sin]
  simp

/-- Quantitative decay of the original full-circle horizontal conormal flux.
The constant uses only the original end data and the horizontal functional. -/
theorem physical_flux_bound (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (hfar : 2 * D.R < r) :
    |∫ p, mvfderiv I (L ∘ frameBase D) p (outwardConormal D p)
      ∂lengthMeasure D hRr hr| ≤
      ((radialErrorConstant D + angularErrorConstant D) * ‖L‖ / r) * (2 * Real.pi) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hbound (θ : ℝ) :
      ‖density D L r θ - r * L (polarRadial θ)‖ ≤
        (radialErrorConstant D + angularErrorConstant D) * ‖L‖ / r := by
    have hb := coefficient_bounds D hfar hr.le θ
    have hrad : |L (polarRadial θ)| ≤ ‖L‖ := by
      simpa [Real.norm_eq_abs, norm_polarRadial] using L.le_opNorm (polarRadial θ)
    have hang : |L (polarAngular r θ)| ≤ ‖L‖ * r := by
      simpa [Real.norm_eq_abs, norm_polarAngular r θ hr₀] using L.le_opNorm (polarAngular r θ)
    obtain ⟨hA, hB⟩ := errorConstants_nonneg D
    calc
      _ = |(radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ - r) *
            L (polarRadial θ) +
          angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarAngular r θ)| := by
        rw [Real.norm_eq_abs]
        congr 1
        unfold density
        ring
      _ ≤ |radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ - r| *
            |L (polarRadial θ)| +
          |angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ| * |L (polarAngular r θ)| := by
        simpa only [abs_mul] using abs_add_le
          ((radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ - r) * L (polarRadial θ))
          (angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * L (polarAngular r θ))
      _ ≤ radialErrorConstant D / r * ‖L‖ + angularErrorConstant D / r ^ 3 * (‖L‖ * r) := by
        exact add_le_add
          (mul_le_mul hb.1 hrad (abs_nonneg _) (by positivity))
          (mul_le_mul hb.2 hang (abs_nonneg _) (by positivity))
      _ = radialErrorConstant D * ‖L‖ / r + angularErrorConstant D * ‖L‖ / r ^ 2 := by
        field_simp
      _ ≤ radialErrorConstant D * ‖L‖ / r + angularErrorConstant D * ‖L‖ / r := by
        gcongr
        nlinarith
      _ = _ := by ring
  rw [physical_integral_eq D L hRr hr]
  have heq : (∫ θ in 0..2 * Real.pi, density D L r θ) =
      ∫ θ in 0..2 * Real.pi, density D L r θ - r * L (polarRadial θ) := by
    have hc : Continuous (fun θ ↦ r * L (polarRadial θ)) :=
      continuous_const.mul (L.continuous.comp (by unfold polarRadial; fun_prop))
    rw [intervalIntegral.integral_sub ((continuous_density D L hRr hr₀).intervalIntegrable 0 (2 * Real.pi))
      (hc.intervalIntegrable 0 (2 * Real.pi)),
      integral_radial_zero, sub_zero]
  rw [heq]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (fun θ _ ↦ hbound θ)

/-- One scalar function reads the full physical horizontal flux at every
admissible radius, with an ordinary limit zero at infinity. Every physical
section integral is genuinely integrable. This does not assert constancy. -/
theorem exists_physical_flux_tendsto_zero (D : ExteriorRegularGraphEnd F)
    (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    ∃ J : ℝ → ℝ,
      (∀ (r : ℝ) (hRr : D.R < r) (hr : 1 < r),
        Integrable (fun p ↦ mvfderiv I (L ∘ frameBase D) p (outwardConormal D p))
          (lengthMeasure D hRr hr) ∧
        J r = ∫ p, mvfderiv I (L ∘ frameBase D) p (outwardConormal D p)
          ∂lengthMeasure D hRr hr) ∧
      Tendsto J atTop (𝓝 0) := by
  let J : ℝ → ℝ := fun r ↦ ∫ θ in 0..2 * Real.pi, density D L r θ
  refine ⟨J, ?_, ?_⟩
  · intro r hRr hr
    exact ⟨integrable_horizontal_conormal D L hRr hr, (physical_integral_eq D L hRr hr).symm⟩
  · have hmajor : Tendsto (fun r : ℝ ↦
        ((radialErrorConstant D + angularErrorConstant D) * ‖L‖ / r) * (2 * Real.pi))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const (2 * Real.pi)
    apply squeeze_zero_norm' ?_ hmajor
    filter_upwards [eventually_gt_atTop (max (2 * D.R) 1)] with r hr
    have hfar : 2 * D.R < r := (le_max_left _ _).trans_lt hr
    have hr₁ : 1 < r := (le_max_right _ _).trans_lt hr
    have hRr : D.R < r := by linarith [D.hR]
    rw [show J r = ∫ p, mvfderiv I (L ∘ frameBase D) p (outwardConormal D p)
      ∂lengthMeasure D hRr hr₁ from (physical_integral_eq D L hRr hr₁).symm]
    simpa only [Real.norm_eq_abs] using physical_flux_bound D L hRr hr₁ hfar

end SteklovLean.RegularEndHorizontalFlux

/-- info: 'SteklovLean.RegularEndHorizontalFlux.mvfderiv_horizontal_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalFlux.mvfderiv_horizontal_tangentFrame

/-- info: 'SteklovLean.RegularEndHorizontalFlux.sectionSpeed_mul_horizontal_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalFlux.sectionSpeed_mul_horizontal_conormal

/-- info: 'SteklovLean.RegularEndHorizontalFlux.integrable_horizontal_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalFlux.integrable_horizontal_conormal

/-- info: 'SteklovLean.RegularEndHorizontalFlux.physical_flux_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalFlux.physical_flux_bound

/-- info: 'SteklovLean.RegularEndHorizontalFlux.exists_physical_flux_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalFlux.exists_physical_flux_tendsto_zero
