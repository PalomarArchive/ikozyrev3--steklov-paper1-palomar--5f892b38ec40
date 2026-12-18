module

public import SteklovLean.RegularEndHorizontalCover
public import SteklovLean.RegularEndHorizontalFlux
public import SteklovLean.CylinderClosedPrimitive

@[expose] public section

/-! # Zero period and a constructed horizontal conjugate on the original end cover

The exact angular reading is the physical conormal derivative times the
original section speed. Its full integral tends to zero by the previously
proved geometric flux decay. Original minimality makes the covering form
closed, so the whole-cover primitive is periodic and every physical period
is exactly zero. Neither closedness nor a primitive is an end-data input.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology Interval
namespace SteklovLean.RegularEndHorizontalPeriod
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph RegularEndCompactCore
open RegularEndHorizontalClosedForm RegularEndHorizontalCover RegularEndHorizontalFlux
open RegularEndTangentFrame RegularEndSectionConormal RegularEndSectionCurve
open RegularEndSectionLength RegularEndPolarFlux RegularEndClosedTail

/-- The first horizontal linear coordinate in the end's own ambient frame. -/
def firstHorizontal : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (polarCoordinateOrthonormalBasis.toBasis.coord 0).toContinuousLinearMap

private theorem angular_eq_density (f : WithLp 2 (ℝ × ℝ) → ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    coverForm f (r, θ) (0, 1) =
      radialCoefficient (fderiv ℝ f (polarBase r θ)) r θ * firstHorizontal (polarRadial θ) +
      angularCoefficient (fderiv ℝ f (polarBase r θ)) r θ * firstHorizontal (polarAngular r θ) := by
  let f' := fderiv ℝ f (polarBase r θ)
  have hdet : Real.sqrt (polarGraphMetricDet f' r θ) =
      r * Real.sqrt (1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (f' (polarCoordinateOrthonormalBasis 1)) ^ 2) := by
    rw [polarGraphMetricDet_eq_sq_mul_cartesianDet, graphPullbackMetric_cartesian_det,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [coverForm_apply]
  simp only [zero_smul, one_smul, zero_add]
  rw [horizontalConjugateForm_apply]
  change _ = radialCoefficient f' r θ * firstHorizontal (polarRadial θ) +
    angularCoefficient f' r θ * firstHorizontal (polarAngular r θ)
  unfold radialCoefficient angularCoefficient
  rw [hdet]
  rw [polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis,
    polarRadial_eq_cos_smul_basis_add_sin_smul_basis]
  simp only [map_add, map_smul, smul_eq_mul]
  simp [firstHorizontal]
  have hsne : Real.sqrt (1 + (f' (polarCoordinateOrthonormalBasis 0)) ^ 2 +
      (f' (polarCoordinateOrthonormalBasis 1)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  dsimp only [f'] at hdet hsne ⊢
  field_simp
  linear_combination
    ((fderiv ℝ f (polarBase r θ) (polarCoordinateOrthonormalBasis 0)) *
      (fderiv ℝ f (polarBase r θ) (polarCoordinateOrthonormalBasis 1)) * Real.sin θ -
      (fderiv ℝ f (polarBase r θ) (polarCoordinateOrthonormalBasis 1)) ^ 2 * Real.cos θ) *
      (Real.sin_sq_add_cos_sq θ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

section TwiceSmooth
variable [IsManifold I 2 M]

/-- The angular component is literally the true physical conormal reading
with its actual arclength density and outward orientation. -/
theorem angular_eq_sectionSpeed_conormal (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    coverForm D.f (r, θ) (0, 1) = sectionSpeed D hRr hr θ *
      mvfderiv I (firstHorizontal ∘ frameBase D) (circlePoint D hRr hr θ)
        (outwardConormal D (circlePoint D hRr hr θ)) := by
  rw [sectionSpeed_mul_horizontal_conormal]
  exact angular_eq_density D.f (zero_lt_one.trans hr) θ

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The full covering period equals the original physical section integral. -/
theorem angular_integral_eq_physical_flux (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) :
    (∫ θ in 0..2 * Real.pi, coverForm D.f (r, θ) (0, 1)) =
      ∫ p, mvfderiv I (firstHorizontal ∘ frameBase D) p (outwardConormal D p)
        ∂lengthMeasure D hRr hr := by
  rw [integral_lengthMeasure_interval D hRr hr _ 0]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← sectionSpeed_eq_norm_deriv, smul_eq_mul, angular_eq_sectionSpeed_conormal]

private theorem period_tendsto_zero (D : ExteriorRegularGraphEnd F) :
    Tendsto (fun r : ℝ ↦ ∫ θ in 0..2 * Real.pi, coverForm D.f (r, θ) (0, 1))
      atTop (𝓝 0) := by
  obtain ⟨J, hJ, hlim⟩ := exists_physical_flux_tendsto_zero D firstHorizontal
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (max D.R 1)] with r hr
  have hRr := (le_max_left D.R 1).trans_lt hr
  have hr1 := (le_max_right D.R 1).trans_lt hr
  exact (hJ r hRr hr1).2.trans (angular_integral_eq_physical_flux D hRr hr1).symm

end TwiceSmooth

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [IsManifold I ∞ M]

/-- The exact minimal graph equation constructs a C2 conjugate on the whole
cover with zero periods. -/
theorem exists_periodic_horizontal_primitive_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 v {z | max D.R 1 < z.1} ∧
      (∀ z, max D.R 1 < z.1 → HasFDerivAt v (coverForm D.f z) z) ∧
      (∀ r, max D.R 1 < r → Function.Periodic (fun θ ↦ v (r, θ)) (2 * Real.pi)) ∧
      (∀ r, max D.R 1 < r → (∫ θ in 0..2 * Real.pi, coverForm D.f (r, θ) (0, 1)) = 0) ∧
      ∀ (r : ℝ) (hRr : D.R < r) (hr : 1 < r),
        Integrable (fun p ↦ mvfderiv I (firstHorizontal ∘ frameBase D) p (outwardConormal D p))
          (lengthMeasure D hRr hr) ∧
        (∫ p, mvfderiv I (firstHorizontal ∘ frameBase D) p (outwardConormal D p)
          ∂lengthMeasure D hRr hr) = 0 := by
  obtain ⟨v, hv, hdv, hp, hz⟩ := CylinderClosedPrimitive.exists_periodic_primitive
    (max D.R 1) (coverForm D.f) (contDiffOn_coverForm D)
    (fderiv_coverForm_symmetric_of_minimalGraphEquation D hgraph)
    (fun z _ ↦ coverForm_periodic D.f z)
    (period_tendsto_zero D)
  refine ⟨v, hv, hdv, hp, hz, ?_⟩
  intro r hRr hr
  exact ⟨integrable_horizontal_conormal D firstHorizontal hRr hr,
    (angular_integral_eq_physical_flux D hRr hr).symm.trans (hz r (max_lt hRr hr))⟩

/-- Original minimal end geometry constructs a C2 conjugate on the whole
cover with zero periods. Every actual physical horizontal flux is integrable
and exactly zero. There is no assumed primitive or period equation. -/
theorem exists_periodic_horizontal_primitive (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 v {z | max D.R 1 < z.1} ∧
      (∀ z, max D.R 1 < z.1 → HasFDerivAt v (coverForm D.f z) z) ∧
      (∀ r, max D.R 1 < r → Function.Periodic (fun θ ↦ v (r, θ)) (2 * Real.pi)) ∧
      (∀ r, max D.R 1 < r →
        (∫ θ in 0..2 * Real.pi, coverForm D.f (r, θ) (0, 1)) = 0) ∧
      ∀ (r : ℝ) (hRr : D.R < r) (hr : 1 < r),
        Integrable (fun p ↦ mvfderiv I (firstHorizontal ∘ frameBase D) p
          (outwardConormal D p)) (lengthMeasure D hRr hr) ∧
        (∫ p, mvfderiv I (firstHorizontal ∘ frameBase D) p
          (outwardConormal D p) ∂lengthMeasure D hRr hr) = 0 :=
  exists_periodic_horizontal_primitive_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndHorizontalPeriod

/-- info: 'SteklovLean.RegularEndHorizontalPeriod.firstHorizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalPeriod.firstHorizontal

/-- info: 'SteklovLean.RegularEndHorizontalPeriod.angular_eq_sectionSpeed_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalPeriod.angular_eq_sectionSpeed_conormal

/-- info: 'SteklovLean.RegularEndHorizontalPeriod.angular_integral_eq_physical_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalPeriod.angular_integral_eq_physical_flux

/-- info: 'SteklovLean.RegularEndHorizontalPeriod.exists_periodic_horizontal_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalPeriod.exists_periodic_horizontal_primitive

/-- info: 'SteklovLean.RegularEndHorizontalPeriod.exists_periodic_horizontal_primitive_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalPeriod.exists_periodic_horizontal_primitive_of_minimalGraphEquation
