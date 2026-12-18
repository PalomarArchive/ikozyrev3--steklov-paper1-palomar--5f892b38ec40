module

public import SteklovLean.RegularEndRadialCutGreen

@[expose] public section

/-! # Original area-null sets are null on almost every physical section
Strict positivity of the existing area and length densities permits exact
null-set transport. Fubini is used only in the valid area-to-slices direction
for arbitrary predicates; no measurability of a predicate is tacitly assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal
namespace SteklovLean.RegularEndSectionNullSets
open RegularEndCoordinateGrowth RegularEndCoordinateLiteralIntegrability
open RegularEndCoordinateStrongW22 GraphInducedAreaBridge RegularEndGraph
open RegularEndRadialProduct RegularEndRadialCoarea RegularEndSectionLength
open RegularEndSectionCylinder RegularEndPhysicalArea RegularEndFramedConstruction
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail

/-- The existing strictly positive geometric area has exactly the old cylinder-product null sets. -/
theorem ae_area_iff_product {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (P : positiveExteriorCylinderDomain R → Prop) :
    (∀ᵐ p ∂positiveLiteralGraphGeometricAreaMeasure hR f, P p) ↔
      ∀ᵐ p ∂positiveExteriorCylinderProductMeasure R, P p := by
  have hm : Measurable (fun p : positiveExteriorCylinderDomain R ↦
      (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1) : ℝ≥0∞)) :=
    (continuous_real_toNNReal.comp (continuous_positiveLiteralGraphAreaFactor hR hf)).measurable.coe_nnreal_ennreal
  have hn (p : positiveExteriorCylinderDomain R) :
      (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1) : ℝ≥0∞) ≠ 0 := by
    apply ENNReal.coe_ne_zero.mpr
    apply ne_of_gt
    apply Real.toNNReal_pos.mpr
    exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (one_le_graphCartesianCoordinateAreaDensity _ _))
  rw [positiveLiteralGraphGeometricAreaMeasure, Measure.ae_ennreal_smul_measure_iff
    (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0), positiveLiteralGraphAreaMeasure,
    ae_withDensity_iff hm]
  simp only [hn, Ne, not_false_eq_true, true_implies]

/-- An area-a.e. statement holds on almost every angular slice in the actual product coordinates. -/
theorem ae_area_slices {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (P : positiveExteriorCylinderDomain R → Prop)
    (hP : ∀ᵐ p ∂positiveLiteralGraphGeometricAreaMeasure hR f, P p) :
    ∀ᵐ t ∂radialMeasure R, ∀ᵐ θ ∂AddCircle.haarAddCircle,
      P ((productEquiv R).symm (t, θ)) := by
  have hp := (ae_area_iff_product hR hf P).mp hP
  have hmap : ∀ᵐ p ∂Measure.map (productEquiv R) (positiveExteriorCylinderProductMeasure R),
      P ((productEquiv R).symm p) := by
    apply (productEquiv R).measurableEmbedding.ae_map_iff.mpr
    simpa only [MeasurableEquiv.symm_apply_apply] using hp
  rw [(measurePreserving_productEquiv R).map_eq] at hmap
  exact Measure.ae_ae_of_ae_prod hmap

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Null sets for actual physical cut length are read on the same old cylinder points. -/
theorem ae_cut_iff (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (t : RadialDomain (framedDatum D hRS).R) (P : M → Prop) :
    (∀ᵐ p ∂cutMeasure D hRS t, P p) ↔
      ∀ᵐ θ ∂AddCircle.haarAddCircle,
        P (cylinderPoint D hRS ((productEquiv (framedDatum D hRS).R).symm (t, θ))) := by
  rw [cutMeasure, lengthMeasure, (measurableEmbedding_sectionCircle D _ _).ae_map_iff,
    ae_angularLengthMeasure_iff, AddCircle.volume_eq_smul_haarAddCircle,
    Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0),
    ← cylinderSlice_eq_sectionCircle]
  · rfl
  · exact (max_lt_iff.mp (show max (Real.log (framedDatum D hRS).R) 0 < t.1 from t.2)).2

/-- A statement holding almost everywhere in the original end area holds on almost every physical cut. -/
theorem ae_cut_of_ae_area (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (P : M → Prop)
    (hP : ∀ᵐ p ∂positiveLiteralGraphGeometricAreaMeasure (framedDatum D hRS).hR (framedDatum D hRS).f,
      P (cylinderPoint D hRS p)) :
    ∀ᵐ t ∂radialMeasure (framedDatum D hRS).R, ∀ᵐ p ∂cutMeasure D hRS t, P p := by
  have hf : ContDiff ℝ 1 (framedDatum D hRS).f := (framedDatum D hRS).hf.of_le (by norm_num)
  have h := ae_area_slices (framedDatum D hRS).hR hf (fun p ↦ P (cylinderPoint D hRS p)) hP
  exact h.mono fun t ht ↦ (ae_cut_iff D hRS t P).mpr ht

variable [SecondCountableTopology M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] WithLp 2 (ℝ × ℝ))
  (μ : Measure (WithLp 2 (ℝ × ℝ))) [μ.IsAddHaarMeasure]

/-- The original physical Riemannian null sets restrict and transport to almost every genuine section. -/
theorem ae_cut_of_ae_physical (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (P : M → Prop) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∀ᵐ p ∂Pointwise.riemannianMeasure I μ (FullChartAffineWeakJet.halfSpaceBasis e), P p) →
      ∀ᵐ t ∂radialMeasure (framedDatum D hRS).R, ∀ᵐ p ∂cutMeasure D hRS t, P p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro hP
  have ht := ae_restrict_of_ae (s := D.endSet ∩ {p | S < frameRadius D p}) hP
  rw [riemannianMeasure_restrict_eq_scaled_area e μ D hRS,
    Measure.ae_ennreal_smul_measure_iff (ne_of_gt (AffineHaarWeakTransport.haarFactor_pos μ volume
      (FullChartAffineWeakJet.coordinateFrame e))),
    (measurableEmbedding_cylinderPoint D hRS).ae_map_iff] at ht
  exact ae_cut_of_ae_area D hRS P ht

end SteklovLean.RegularEndSectionNullSets

/-- info: 'SteklovLean.RegularEndSectionNullSets.ae_area_iff_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionNullSets.ae_area_iff_product

/-- info: 'SteklovLean.RegularEndSectionNullSets.ae_area_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionNullSets.ae_area_slices

/-- info: 'SteklovLean.RegularEndSectionNullSets.ae_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionNullSets.ae_cut_iff

/-- info: 'SteklovLean.RegularEndSectionNullSets.ae_cut_of_ae_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionNullSets.ae_cut_of_ae_area

/-- info: 'SteklovLean.RegularEndSectionNullSets.ae_cut_of_ae_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionNullSets.ae_cut_of_ae_physical
