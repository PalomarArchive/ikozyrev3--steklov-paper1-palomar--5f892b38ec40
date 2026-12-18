module

public import SteklovLean.RiemannianMeasureNormalization
public import SteklovLean.RegularEndClosedTail
public import SteklovLean.RegularEndGraphTransitionVolume

@[expose] public section

/-! # Exact area transport for an original independently framed end
The smaller end is the literal radial tail of the original surface. Its
constructed cylinder chart transports geometric graph area to the original
physical measure, retaining the exact original Haar factor and induced metric.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal
namespace SteklovLean.RegularEndPhysicalArea
open ImmersionCoordinates ImmersionPullbackMetric ImmersionEuclideanFrame
open RegularEndCompactCore RegularEndClosedTail RegularEndFramedConstruction
open RegularEndCartesianRestriction RegularEndSmoothParametrization
open RegularEndGraph RegularEndGraphTransportConstructor RegularEndGraphAtlasConstructor
open RegularEndCoordinateGrowth RegularEndCoordinateLiteralIntegrability
open FullChartAffineWeakJet AffineHaarWeakTransport RiemannianMeasureNormalization

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The restricted original chart has exactly the original radial tail as its image. -/
theorem restrictedEnd_eq_radiusTail (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R ≤ S) :
    restrictedEnd hRS D.chart = D.endSet ∩ {p | S < frameRadius D p} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(D.chart (baseInclusion hRS x)).2, ?_⟩
    change S < frameRadius D _
    rw [frameRadius_chart]
    exact x.2.1
  · rintro ⟨hp, hr⟩
    let x := D.chart.symm ⟨p, hp⟩
    have hx : (D.chart x : M) = p := by simp [x]
    rw [← hx, mem_restrictedEnd_iff]
    rw [← frameRadius_chart D x, hx]
    exact hr

/-- The global C2 height extension does not replace the actual surface tail. -/
theorem framedDatum_endSet_eq_radiusTail (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) :
    (framedDatum D hRS).identification.toSmooth.toImmersed.endSet =
      D.endSet ∩ {p | S < frameRadius D p} := by
  rw [framedDatum_endSet, restrictedEnd_eq_radiusTail]

/-- The actual surface point of the constructed cylinder chart of this tail. -/
def cylinderPoint (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    positiveExteriorCylinderDomain (framedDatum D hRS).R → M :=
  fun p ↦ ((framedDatum D hRS).identification.toSmooth.toImmersed.chart I
    (framedDatum D hRS).hf.continuous p : M)

/-- The chart reads the radius of the original immersion in this end's own frame. -/
theorem frameRadius_cylinderPoint (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    frameRadius D (cylinderPoint D hRS p) = Real.exp (p.1.1 : ℝ) :=
  (framedDatum D hRS).identification.toSmooth.toImmersed.immersionPlanarRadius_chart I
    (framedDatum D hRS).hf.continuous p

/-- Every cylinder point lies in the literal original radial tail. -/
theorem cylinderPoint_mem_radiusTail (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    cylinderPoint D hRS p ∈ D.endSet ∩ {q | S < frameRadius D q} := by
  rw [← framedDatum_endSet_eq_radiusTail D hRS]
  exact ((framedDatum D hRS).identification.toSmooth.toImmersed.chart I
    (framedDatum D hRS).hf.continuous p).2

variable [MeasurableSpace M] [BorelSpace M]

/-- The actual cylinder-to-surface map preserves measurable structure on its image. -/
theorem measurableEmbedding_cylinderPoint (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) : MeasurableEmbedding (cylinderPoint D hRS) := by
  let Q := framedDatum D hRS
  exact (MeasurableEmbedding.subtype_coe
    Q.identification.toSmooth.toImmersed.endSet_open.measurableSet).comp
      (Q.identification.toSmooth.toImmersed.chart I Q.hf.continuous).measurableEmbedding

variable [SecondCountableTopology M] [IsManifold I 2 M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] WithLp 2 (ℝ × ℝ))
  (μ : Measure (WithLp 2 (ℝ × ℝ))) [μ.IsAddHaarMeasure]

/-- Exact geometric area transport on the original radial tail, with the original
immersion metric and arbitrary original Haar normalization. No area identity is an input. -/
theorem riemannianMeasure_restrict_eq_scaled_area (D : ExteriorRegularGraphEnd F)
    {S : ℝ} (hRS : D.R < S) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (Pointwise.riemannianMeasure (M := M) I μ (halfSpaceBasis e)).restrict
        (D.endSet ∩ {p | S < frameRadius D p}) =
      haarFactor μ volume (coordinateFrame e) •
        Measure.map (cylinderPoint D hRS) (positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f) := by
  let Q := framedDatum D hRS
  have harea := RegularEndGraphTransitionVolume.riemannianMeasure_restrict_eq_map_geometricArea I
    (RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.transitionAtlas
      I Q.identification.toSmooth)
  rw [pullbackMetric_postcompose] at harea
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  have hn := measure_eq_haarFactor_smul_canonical (M := M) e μ I
    polarCoordinateOrthonormalBasis.toBasis
  simp only [OrthonormalBasis.addHaar_eq_volume] at hn
  rw [hn, Measure.restrict_smul]
  congr 1
  rw [← framedDatum_endSet_eq_radiusTail D hRS]
  exact harea

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Integrability is equivalent in the actual physical tail and its actual cylinder chart. -/
theorem integrableOn_radiusTail_iff (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (f : M → V) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    IntegrableOn f (D.endSet ∩ {p | S < frameRadius D p})
        (Pointwise.riemannianMeasure (M := M) I μ (halfSpaceBasis e)) ↔
      Integrable (fun p ↦ f (cylinderPoint D hRS p))
        (positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  unfold IntegrableOn
  rw [riemannianMeasure_restrict_eq_scaled_area e μ D hRS,
    integrable_smul_measure (ne_of_gt (haarFactor_pos μ volume (coordinateFrame e)))
      (haarFactor_ne_top μ volume (coordinateFrame e))]
  exact (measurableEmbedding_cylinderPoint D hRS).integrable_map_iff

/-- The original physical tail integral equals its genuine cylinder area integral,
with precisely the same Haar factor as the already proved physical Green identity. -/
theorem integral_radiusTail (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (f : M → V) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∫ p in D.endSet ∩ {p | S < frameRadius D p}, f p
        ∂Pointwise.riemannianMeasure (M := M) I μ (halfSpaceBasis e)) =
      (haarFactor μ volume (coordinateFrame e)).toReal •
        ∫ p, f (cylinderPoint D hRS p) ∂positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  rw [riemannianMeasure_restrict_eq_scaled_area e μ D hRS, integral_smul_measure,
    (measurableEmbedding_cylinderPoint D hRS).integral_map]

end SteklovLean.RegularEndPhysicalArea

/-- info: 'SteklovLean.RegularEndPhysicalArea.restrictedEnd_eq_radiusTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.restrictedEnd_eq_radiusTail

/-- info: 'SteklovLean.RegularEndPhysicalArea.framedDatum_endSet_eq_radiusTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.framedDatum_endSet_eq_radiusTail

/-- info: 'SteklovLean.RegularEndPhysicalArea.cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.cylinderPoint

/-- info: 'SteklovLean.RegularEndPhysicalArea.frameRadius_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.frameRadius_cylinderPoint

/-- info: 'SteklovLean.RegularEndPhysicalArea.cylinderPoint_mem_radiusTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.cylinderPoint_mem_radiusTail

/-- info: 'SteklovLean.RegularEndPhysicalArea.measurableEmbedding_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.measurableEmbedding_cylinderPoint

/-- info: 'SteklovLean.RegularEndPhysicalArea.riemannianMeasure_restrict_eq_scaled_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.riemannianMeasure_restrict_eq_scaled_area

/-- info: 'SteklovLean.RegularEndPhysicalArea.integrableOn_radiusTail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.integrableOn_radiusTail_iff

/-- info: 'SteklovLean.RegularEndPhysicalArea.integral_radiusTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalArea.integral_radiusTail
