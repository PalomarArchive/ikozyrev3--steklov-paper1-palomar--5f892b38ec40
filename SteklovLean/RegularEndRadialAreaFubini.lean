module

public import SteklovLean.RegularEndRadialProduct

@[expose] public section

/-! # Radial Fubini for the existing geometric end area
The old positive graph area, including its geometric factor 2*pi, is
integrated in the exact radial product coordinates. Slice integrability
is a consequence of area integrability.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SteklovLean.RegularEndRadialAreaFubini
open HuberOssermanGraphCarrier RegularEndCoordinateGrowth RegularEndGraph
open RegularEndCoordinateLiteralIntegrability RegularEndCoordinateStrongW22
open GraphInducedAreaBridge RegularEndRadialProduct

private theorem factor_nonneg {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (p : positiveExteriorCylinderDomain R) :
    0 ≤ literalGraphCylinderNormalizedAreaFactor hR f p.1 := by
  exact mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weight the original cylinder function by the existing graph area density. -/
def weightedDensity {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (u : positiveExteriorCylinderDomain R → V) (p : positiveExteriorCylinderDomain R) : V :=
  literalGraphCylinderNormalizedAreaFactor hR f p.1 • u p

/-- Exact integrability equivalence between geometric area and its density over the old product. -/
theorem integrable_area_iff {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (u : positiveExteriorCylinderDomain R → V) :
    Integrable u (positiveLiteralGraphGeometricAreaMeasure hR f) ↔
      Integrable (weightedDensity hR f u) (positiveExteriorCylinderProductMeasure R) := by
  have hm : Measurable (fun p : positiveExteriorCylinderDomain R ↦
      Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1)) :=
    (continuous_real_toNNReal.comp (continuous_positiveLiteralGraphAreaFactor hR hf)).measurable
  rw [positiveLiteralGraphGeometricAreaMeasure, integrable_smul_measure
    (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0) ENNReal.ofReal_ne_top,
    positiveLiteralGraphAreaMeasure, integrable_withDensity_iff_integrable_coe_smul hm]
  simp only [Real.coe_toNNReal _ (factor_nonneg hR f _)]
  rfl

/-- The old area integral is exactly 2*pi times its density-weighted product integral. -/
theorem integral_area {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (u : positiveExteriorCylinderDomain R → V) :
    (∫ p, u p ∂positiveLiteralGraphGeometricAreaMeasure hR f) =
      (2 * Real.pi) • ∫ p, weightedDensity hR f u p ∂positiveExteriorCylinderProductMeasure R := by
  have hm : Measurable (fun p : positiveExteriorCylinderDomain R ↦
      Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1)) :=
    (continuous_real_toNNReal.comp (continuous_positiveLiteralGraphAreaFactor hR hf)).measurable
  rw [positiveLiteralGraphGeometricAreaMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), positiveLiteralGraphAreaMeasure,
    integral_withDensity_eq_integral_smul hm]
  change (2 * Real.pi) • (∫ p, ((Real.toNNReal
    (literalGraphCylinderNormalizedAreaFactor hR f p.1)) : ℝ) • u p
      ∂positiveExteriorCylinderProductMeasure R) = _
  simp only [Real.coe_toNNReal _ (factor_nonneg hR f _), weightedDensity]

/-- Area integrability yields almost-everywhere integrability of actual weighted angular slices. -/
theorem integrable_area_slices {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (u : positiveExteriorCylinderDomain R → V)
    (hu : Integrable u (positiveLiteralGraphGeometricAreaMeasure hR f)) :
    ∀ᵐ t ∂radialMeasure R, Integrable
      (fun θ ↦ weightedDensity hR f u ((productEquiv R).symm (t, θ))) AddCircle.haarAddCircle :=
  integrable_slices R _ ((integrable_area_iff hR hf u).mp hu)

/-- Fubini with derived radial integrability and the exact geometric angular normalization. -/
theorem integral_area_slices {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (u : positiveExteriorCylinderDomain R → V)
    (hu : Integrable u (positiveLiteralGraphGeometricAreaMeasure hR f)) :
    Integrable (fun t ↦ ∫ θ, weightedDensity hR f u ((productEquiv R).symm (t, θ))
        ∂AddCircle.haarAddCircle) (radialMeasure R) ∧
      (∫ p, u p ∂positiveLiteralGraphGeometricAreaMeasure hR f) =
        (2 * Real.pi) • ∫ t, ∫ θ,
          weightedDensity hR f u ((productEquiv R).symm (t, θ))
            ∂AddCircle.haarAddCircle ∂radialMeasure R := by
  obtain ⟨hi, he⟩ := integral_slices R _ ((integrable_area_iff hR hf u).mp hu)
  exact ⟨hi, (integral_area hR hf u).trans (congrArg (fun v ↦ (2 * Real.pi) • v) he)⟩

end SteklovLean.RegularEndRadialAreaFubini

/-- info: 'SteklovLean.RegularEndRadialAreaFubini.weightedDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaFubini.weightedDensity

/-- info: 'SteklovLean.RegularEndRadialAreaFubini.integrable_area_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaFubini.integrable_area_iff

/-- info: 'SteklovLean.RegularEndRadialAreaFubini.integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaFubini.integral_area

/-- info: 'SteklovLean.RegularEndRadialAreaFubini.integrable_area_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaFubini.integrable_area_slices

/-- info: 'SteklovLean.RegularEndRadialAreaFubini.integral_area_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaFubini.integral_area_slices
