module

public import SteklovLean.RegularEndGraphMetric
public import SteklovLean.HuberOssermanGraphCarrier

@[expose] public section

/-!
# Literal graph induced-area bridge

This file separates two facts which must not be conflated.

* A `C¹` Euclidean graph carries exactly two-dimensional Hausdorff measure with Cartesian
  density `sqrt (det g) = sqrt (1 + |Df|²)`.
* The literal logarithmic-polar graph chart is not in general conformal.  Its normalized
  cylinder density is `exp (2t) * sqrt (1 + |Df|²)`, rather than the flat model density
  `exp (2t)` alone.

The remaining geometric seam is therefore only the standard change of variables between the
typed quotient cylinder and the Cartesian exterior base (including the normalization of Haar
measure on the circle), followed by the library identification of Hausdorff measure on the
embedded graph with the intrinsic Riemannian measure.
-/

open scoped ENNReal
open MeasureTheory Set

namespace SteklovLean.GraphInducedAreaBridge

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier

abbrev GraphBase := WithLp 2 (ℝ × ℝ)
abbrev GraphAmbient := WithLp 2 (GraphBase × ℝ)

/-- The already proved setwise nonlinear graph-area formula upgrades to equality of measures:
the pushforward of the exact Cartesian `sqrt(det g)` density is literal two-dimensional
Euclidean Hausdorff measure restricted to the graph. -/
theorem graphCartesianCoordinateAreaMeasureOnAmbient_eq_hausdorff_restrict_range
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    graphCartesianCoordinateAreaMeasureOnAmbient f =
      μHE[2].restrict (Set.range (graphMap f)) := by
  ext s hs
  rw [graphCartesianCoordinateAreaMeasureOnAmbient_apply hf.continuous hs,
    Measure.restrict_apply hs]
  have hpre : MeasurableSet ((graphMap f) ⁻¹' s) :=
    hs.preimage (continuous_graphMap hf.continuous).measurable
  have himage : graphMap f '' ((graphMap f) ⁻¹' s) = s ∩ Set.range (graphMap f) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, ⟨x, rfl⟩⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, hy, rfl⟩
  rw [← himage, ← finrank_cartesianGraphSource,
    euclideanHausdorffMeasure_graphMap_image_eq_lintegral_coordinateAreaMeasure_of_measurableSet
      hf hpre]
  rw [graphCartesianCoordinateAreaMeasure, withDensity_apply _ hpre]
  apply setLIntegral_congr_fun hpre
  intro x hx
  unfold graphCartesianCoordinateAreaDensityNNReal
  change ((Real.toNNReal (graphCartesianCoordinateAreaDensity f x) : NNReal) : ENNReal) =
    ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x)
  rw [ENNReal.coe_nnreal_eq]
  congr 1
  exact Real.coe_toNNReal _ (by
    unfold graphCartesianCoordinateAreaDensity
    positivity)

/-- The exact normalized density of a literal graph in the typed logarithmic-polar cylinder.
The quotient circle uses normalized Haar measure, so this is the density *per normalized angular
measure*.  Multiplication by `2 * pi` gives the usual unnormalized geometric area density. -/
noncomputable def literalGraphCylinderNormalizedAreaFactor {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) (p : exteriorCylinderDomain R) : ℝ :=
  Real.exp (2 * (p.1 : ℝ)) *
    graphCartesianCoordinateAreaDensity f
      (exteriorBaseCylinderMap hR p : GraphBase)

/-- The corresponding explicit normalized cylinder coordinate measure.  It is a source measure;
its identification with the graph Hausdorff measure is exactly the remaining quotient-cylinder
change-of-variables seam described above. -/
noncomputable def literalGraphCylinderNormalizedAreaMeasure {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) : Measure (exteriorCylinderDomain R) :=
  (exteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p) : ENNReal))

/-- The literal cylinder density is exactly the flat model density times the Cartesian
`sqrt(det g)` graph factor. -/
theorem literalGraphCylinderNormalizedAreaFactor_eq_model_mul_sqrtDet
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (p : exteriorCylinderDomain R) :
    literalGraphCylinderNormalizedAreaFactor hR f p =
      HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2) *
        Real.sqrt ((LinearMap.BilinForm.toMatrix
          polarCoordinateOrthonormalBasis.toBasis
          (graphPullbackBilinForm
            (fderiv ℝ f (exteriorBaseCylinderMap hR p : GraphBase)))).det) := by
  rw [literalGraphCylinderNormalizedAreaFactor,
    HuberOssermanConformal.modelConformalCoordinateFactorCircle,
    sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv]

/-- A literal graph has at least the flat model density. -/
theorem modelFactor_le_literalGraphCylinderNormalizedAreaFactor
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (p : exteriorCylinderDomain R) :
    HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2) ≤
      literalGraphCylinderNormalizedAreaFactor hR f p := by
  rw [literalGraphCylinderNormalizedAreaFactor,
    HuberOssermanConformal.modelConformalCoordinateFactorCircle]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_graphCartesianCoordinateAreaDensity _ _)

/-- A pointwise slope bound gives the exact elementary upper bound for the graph Jacobian.
This consumes the actual differential bound, not a measure-integrability premise. -/
theorem graphCartesianCoordinateAreaDensity_le_of_fderiv_norm_le
    {f : GraphBase → ℝ} {x : GraphBase} {C : ℝ} (hC : 0 ≤ C)
    (hslope : ‖fderiv ℝ f x‖ ≤ C) :
    graphCartesianCoordinateAreaDensity f x ≤ Real.sqrt (1 + 2 * C ^ 2) := by
  unfold graphCartesianCoordinateAreaDensity
  apply Real.sqrt_le_sqrt
  have h0 := (fderiv ℝ f x).le_opNorm (polarCoordinateOrthonormalBasis 0)
  have h1 := (fderiv ℝ f x).le_opNorm (polarCoordinateOrthonormalBasis 1)
  have hb0 : ‖polarCoordinateOrthonormalBasis 0‖ = 1 :=
    polarCoordinateOrthonormalBasis.norm_eq_one 0
  have hb1 : ‖polarCoordinateOrthonormalBasis 1‖ = 1 :=
    polarCoordinateOrthonormalBasis.norm_eq_one 1
  rw [hb0, mul_one] at h0
  rw [hb1, mul_one] at h1
  have ha0 : |fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact h0.trans hslope
  have ha1 : |fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact h1.trans hslope
  have hs0 : (fderiv ℝ f x (polarCoordinateOrthonormalBasis 0)) ^ 2 ≤ C ^ 2 :=
    (sq_le_sq).2 (by simpa [abs_of_nonneg hC] using ha0)
  have hs1 : (fderiv ℝ f x (polarCoordinateOrthonormalBasis 1)) ^ 2 ≤ C ^ 2 :=
    (sq_le_sq).2 (by simpa [abs_of_nonneg hC] using ha1)
  linarith

/-- Consequently the literal cylinder density is dominated by a constant multiple of the flat
model density whenever the actual graph slope is uniformly bounded on the end. -/
theorem literalGraphCylinderNormalizedAreaFactor_le_model_mul_of_fderiv_norm_le
    {R : ℝ} (hR : 0 < R) {f : GraphBase → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : GraphBase)‖ ≤ C)
    (p : exteriorCylinderDomain R) :
    literalGraphCylinderNormalizedAreaFactor hR f p ≤
      Real.sqrt (1 + 2 * C ^ 2) *
        HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2) := by
  rw [literalGraphCylinderNormalizedAreaFactor,
    HuberOssermanConformal.modelConformalCoordinateFactorCircle]
  have h := graphCartesianCoordinateAreaDensity_le_of_fderiv_norm_le hC (hslope p)
  nlinarith [Real.exp_nonneg (2 * (p.1 : ℝ))]

/-- The explicit measure with the constant slope majorant. -/
noncomputable def literalGraphCylinderSlopeMajorantMeasure
    (R C : ℝ) : Measure (exteriorCylinderDomain R) :=
  (exteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (Real.sqrt (1 + 2 * C ^ 2) *
      HuberOssermanConformal.modelConformalCoordinateFactorCircle
        ((p.1 : ℝ), p.2)) : ENNReal))

/-- The flat model coordinate measure is dominated by the literal graph coordinate measure.
This is a measure-level consequence of the exact graph Jacobian, not an assumed comparison. -/
theorem exteriorCylinderModelConformalMeasure_le_literalGraphCylinderNormalizedAreaMeasure
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) :
    exteriorCylinderModelConformalMeasure R ≤
      literalGraphCylinderNormalizedAreaMeasure hR f := by
  unfold exteriorCylinderModelConformalMeasure
    literalGraphCylinderNormalizedAreaMeasure
  apply withDensity_mono
  filter_upwards [] with p
  apply ENNReal.coe_le_coe.mpr
  exact Real.toNNReal_le_toNNReal
    (modelFactor_le_literalGraphCylinderNormalizedAreaFactor hR f p)

/-- An actual uniform slope bound yields domination by the explicit constant multiple of the
flat density.  No bounded-Jacobian or integrability conclusion is taken as input. -/
theorem literalGraphCylinderNormalizedAreaMeasure_le_slopeMajorant
    {R : ℝ} (hR : 0 < R) {f : GraphBase → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : GraphBase)‖ ≤ C) :
    literalGraphCylinderNormalizedAreaMeasure hR f ≤
      literalGraphCylinderSlopeMajorantMeasure R C := by
  unfold literalGraphCylinderNormalizedAreaMeasure
    literalGraphCylinderSlopeMajorantMeasure
  apply withDensity_mono
  filter_upwards [] with p
  apply ENNReal.coe_le_coe.mpr
  exact Real.toNNReal_le_toNNReal
    (literalGraphCylinderNormalizedAreaFactor_le_model_mul_of_fderiv_norm_le
      hR hC hslope p)

section AxiomCheck

/-- info: 'SteklovLean.GraphInducedAreaBridge.graphCartesianCoordinateAreaMeasureOnAmbient_eq_hausdorff_restrict_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graphCartesianCoordinateAreaMeasureOnAmbient_eq_hausdorff_restrict_range

/-- info: 'SteklovLean.GraphInducedAreaBridge.literalGraphCylinderNormalizedAreaFactor_eq_model_mul_sqrtDet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms literalGraphCylinderNormalizedAreaFactor_eq_model_mul_sqrtDet

/-- info: 'SteklovLean.GraphInducedAreaBridge.graphCartesianCoordinateAreaDensity_le_of_fderiv_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graphCartesianCoordinateAreaDensity_le_of_fderiv_norm_le

/-- info: 'SteklovLean.GraphInducedAreaBridge.literalGraphCylinderNormalizedAreaMeasure_le_slopeMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms literalGraphCylinderNormalizedAreaMeasure_le_slopeMajorant

end AxiomCheck

end SteklovLean.GraphInducedAreaBridge
