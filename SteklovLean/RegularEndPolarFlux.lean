module

public import SteklovLean.RegularEndConormalDensity

@[expose] public section

/-! # Exact original physical flux in polar coordinates
The original conormal and line measure give the radial and mixed coefficients
of the polar graph metric. No orthogonality, conformality, harmonicity or
pointwise regularity of a weak covector is presumed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndPolarFlux
open ImmersionCoordinates RegularEndCompactCore RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve RegularEndSectionLength RegularEndConormalDensity RegularEndGraph
open RegularEndRadialFlux RegularEndRadialCoarea RegularEndRadialProduct RegularEndFramedConstruction

/-- The radial coefficient of conormal times physical angular length. -/
def radialCoefficient (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) : ℝ :=
  (r ^ 2 + (f' (polarAngular r θ)) ^ 2) / Real.sqrt (polarGraphMetricDet f' r θ)

/-- The mixed angular coefficient, with the outward conormal sign. -/
def angularCoefficient (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) : ℝ :=
  -(f' (polarRadial θ) * f' (polarAngular r θ)) / Real.sqrt (polarGraphMetricDet f' r θ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]

/-- The original function/covector antisymmetric product in the true radial tangent. -/
def radialWronskian (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  let p := circlePoint D hRr hr θ
  fv p * du p (radialTangent D (circleBase hRr hr θ)) -
    fu p * dv p (radialTangent D (circleBase hRr hr θ))

/-- The original function/covector antisymmetric product in the true angular tangent. -/
def angularWronskian (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  let p := circlePoint D hRr hr θ
  fv p * du p (angularTangent D (circleBase hRr hr θ)) -
    fu p * dv p (angularTangent D (circleBase hRr hr θ))

/-- Polar density of the actual original physical flux, including its mixed term. -/
def polarFluxDensity (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) : ℝ :=
  radialCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * radialWronskian D hRr hr fu fv du dv θ +
    angularCoefficient (fderiv ℝ D.f (polarBase r θ)) r θ * angularWronskian D hRr hr fu fv du dv θ

/-- Exact pointwise reading of the old physical conormal flux in the original chart. -/
theorem sectionSpeed_mul_fluxDensity (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (θ : ℝ) :
    sectionSpeed D hRr hr θ * fluxDensity D fu fv du dv (circlePoint D hRr hr θ) =
      polarFluxDensity D hRr hr fu fv du dv θ := by
  let p := circlePoint D hRr hr θ
  have hu := sectionSpeed_mul_conormal D hRr hr θ (du p)
  have hv := sectionSpeed_mul_conormal D hRr hr θ (dv p)
  calc
    _ = fv p * (sectionSpeed D hRr hr θ * du p (outwardConormal D p)) -
        fu p * (sectionSpeed D hRr hr θ * dv p (outwardConormal D p)) := by
      dsimp only [fluxDensity, p]
      ring
    _ = _ := by
      rw [hu, hv]
      dsimp only [polarFluxDensity, radialCoefficient, angularCoefficient,
        radialWronskian, angularWronskian, p]
      ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Integration over any angular period gives exactly the unchanged full physical cut flux. -/
theorem integral_flux_eq_polar (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (a : ℝ) :
    (∫ p, fluxDensity D fu fv du dv p ∂lengthMeasure D hRr hr) =
      ∫ θ in a..a + 2 * Real.pi, polarFluxDensity D hRr hr fu fv du dv θ := by
  rw [integral_lengthMeasure_interval D hRr hr _ a]
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  rw [← sectionSpeed_eq_norm_deriv, smul_eq_mul, sectionSpeed_mul_fluxDensity]

/-- The cutFlux already used by the full weak Green theorem has the same exact polar formula. -/
theorem cutFlux_eq_polar (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (t : RadialDomain (framedDatum D hRS).R) (a : ℝ) :
    cutFlux D hRS fu fv du dv t =
      ∫ θ in a..a + 2 * Real.pi, polarFluxDensity D
        (show D.R < Real.exp t.1 from RegularEndSectionCylinder.originalRadius_lt_exp D hRS
          ⟨t.1, (max_lt_iff.mp (show max (Real.log (framedDatum D hRS).R) 0 < t.1 from t.2)).1⟩)
        (Real.one_lt_exp_iff.mpr
          (max_lt_iff.mp (show max (Real.log (framedDatum D hRS).R) 0 < t.1 from t.2)).2)
        fu fv du dv θ := by
  exact integral_flux_eq_polar D _ _ fu fv du dv a

end SteklovLean.RegularEndPolarFlux

/-- info: 'SteklovLean.RegularEndPolarFlux.radialCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.radialCoefficient

/-- info: 'SteklovLean.RegularEndPolarFlux.angularCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.angularCoefficient

/-- info: 'SteklovLean.RegularEndPolarFlux.radialWronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.radialWronskian

/-- info: 'SteklovLean.RegularEndPolarFlux.angularWronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.angularWronskian

/-- info: 'SteklovLean.RegularEndPolarFlux.polarFluxDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.polarFluxDensity

/-- info: 'SteklovLean.RegularEndPolarFlux.sectionSpeed_mul_fluxDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.sectionSpeed_mul_fluxDensity

/-- info: 'SteklovLean.RegularEndPolarFlux.integral_flux_eq_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.integral_flux_eq_polar

/-- info: 'SteklovLean.RegularEndPolarFlux.cutFlux_eq_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPolarFlux.cutFlux_eq_polar
