module

public import SteklovLean.RegularEndArticleSmoothPullbackGeometry
public import SteklovLean.RegularEndArticleCompactCover
public import SteklovLean.HigherCodimensionCoordinateNonplanarity
public import SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic
public import SteklovLean.ImmersionThreeDimensionalBridge
public import SteklovLean.RegularEndStandardMinimalHeightTrace
public import SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral
public import SteklovLean.HigherCodimensionCoordinateNormalization
public import SteklovLean.HigherCodimensionMultiEndNormalization

@[expose] public section

/-!
# Standard three-dimensional spectral geometry from article regular ends

This file connects the fixed-dimensional graph-end construction to the
literal `n = 3` standard-model exterior-FBMS spectral API.  The two immersion
implementations and their pullback metrics agree definitionally at `n = 3`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.RegularEndArticleStandardSpectral

open ConformalArticleAsymptoticExtraction
open ConformalHarmonicSelection
open ConformalLagrangianDictionary
open ConformalPhysicalInteractionMap
open ConformalPhysicalLagrangianNormalization
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateNormalization
open HigherCodimensionCoordinateTransversality
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionStandardExteriorFBMS
open IndependentEndBoundaryCoordinates
open ImmersionThreeDimensionalBridge
open RegularEndArticleCarrier
open RegularEndArticleSmoothPullbackGeometry
open RegularEndConformalEmbedding
open RegularEndFinitePunctureCompactness
open RegularEndGraph
open RegularEndSmoothConformalEnd

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The fixed-dimensional immersion used by the regular-end graph analysis. -/
abbrev fixedImmersion
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2)) :
    ImmersionCoordinates.C2Immersion (M := M) (𝓡∂ 2) :=
  toFixed F

/-- Standard smoothness and minimality supply smooth puncture data for a
selected article end, without any additional immersion upgrade premise. -/
theorem articleSmoothPunctureData_nonempty_of_standardMinimality
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv)) :
    Nonempty (ArticleSmoothPunctureData G) := by
  have hminimalFixed :
      ImmersionMinimalCoordinates.IsMinimalImmersion
        (fixedImmersion F) S.surface_dim :=
    (isMinimalImmersion_toFixed_iff F S.surface_dim).mpr S.minimal
  have hFfixed : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ImmersionCoordinates.Ambient3) ∞
      (fixedImmersion F).toFun := by
    simpa only [fixedImmersion, toFixed_toFun] using S.smooth
  have hFtransport : ContMDiff
      ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv)
      𝓘(ℝ, ImmersionCoordinates.Ambient3) ∞
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv).toFun := by
    exact hFfixed.comp
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡∂ 2) M
        (n := ∞) modelEquiv).symm.contMDiff
  exact articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff G
    (fun D ↦ RegularEndStandardMinimalHeightTrace.minimalGraphEquation
      (fixedImmersion F) modelEquiv D S.surface_dim hminimalFixed) hFtransport

/-- A genuine regular-end chart contains only interior points of the original
standard surface; boundary avoidance is a conclusion, not cover data. -/
theorem boundary_disjoint_regularEnd
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (D : RegularEndCompactCore.ExteriorRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv)) :
    Disjoint ((𝓡∂ 2).boundary M) D.endSet := by
  refine Set.disjoint_left.mpr ?_
  intro p hb hp
  have hI := RegularEndCutoffWeight.isInteriorPoint_of_mem_end D hp
  have hlocal :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡∂ 2) M
      (n := 1) modelEquiv).isLocalDiffeomorph p
  have hstd : (𝓡∂ 2).IsInteriorPoint p :=
    (hlocal.isInteriorPoint_iff (by norm_num)).mpr hI
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p).mp hb hstd

/-- A finite selected family of regular ends simultaneously acquires smooth
puncture data from the one standard minimality hypothesis. -/
theorem finite_articleSmoothPunctureData_nonempty_of_standardMinimality
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv)) :
    Nonempty (∀ l, ArticleSmoothPunctureData (G l)) :=
  ⟨fun l ↦ Classical.choice
    (articleSmoothPunctureData_nonempty_of_standardMinimality F S (G l))⟩

/-- Build the article's analytic geometry from a literal standard exterior
FBMS and a finite selected family of its smooth regular graph ends. -/
def geometry_of_regularEndCover
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet) :
    Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) :=
  RegularEndArticleSmoothPullbackGeometry.geometry_of_regularEndCover
    (fixedImmersion F) S.smooth G A S.proper hK hcover hdisjoint
      (fun l ↦ boundary_disjoint_regularEnd F (A l).D)

/-- The metric of the graph-end geometry is exactly the higher-codimension
`n = 3` pullback metric used by the standard spectral API. -/
theorem metricAtOne_geometry_of_regularEndCover
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet) :
    metricAtOne
        (geometry_of_regularEndCover F S G A hK hcover hdisjoint).metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F := by
  have hboundary := fun l ↦ boundary_disjoint_regularEnd F (A l).D
  let hFfixed : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ImmersionCoordinates.Ambient3) ∞
      (fixedImmersion F).toFun := by
    simpa only [fixedImmersion, toFixed_toFun] using S.smooth
  let standing := standingEndGeometry_of_articleRegularEndCover
    G A S.proper hK hcover hdisjoint hboundary
  have hfixed :=
    RegularEndArticleSmoothPullbackGeometry.metricAtOne_geometry
      (fixedImmersion F) hFfixed G A standing
  calc
    metricAtOne
        (geometry_of_regularEndCover F S G A hK hcover hdisjoint).metric =
        ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
          (fixedImmersion F) := by
      simpa only [geometry_of_regularEndCover,
        RegularEndArticleSmoothPullbackGeometry.geometry_of_regularEndCover,
        standing, hFfixed] using hfixed
    _ = HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F :=
      pullbackMetric_toFixed F

/-- The selected article ends now feed the complete nonempty affine family
of coordinate-compatible Lagrangian normalizations. -/
theorem exists_coordinate_normalization_affineFamily_of_regularEndCover
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (order : J → ℕ)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet)

    (horder : ∀ l, 1 ≤ order l)
    [DecidableEq (ModeIndex J order)] :
    let geom := geometry_of_regularEndCover F S G A hK hcover hdisjoint
    ∃ (D : CorrectedModes order geom)
      (V : AffineSubspace ℝ
        (Matrix (ModeIndex J order) (ModeIndex J order) ℝ)),
      Function.Bijective (kernelPrincipalCoefficientMap order geom) ∧
      EuclideanKernelDataSpace order geom =
        (euclideanInteractionMap order geom D).graph ∧
      (V : Set (Matrix (ModeIndex J order) (ModeIndex J order) ℝ)).Nonempty ∧
      (∀ M₀, M₀ ∈ V ↔ M₀.IsSymm ∧
        EuclideanCoordinateDataSpace F order geom ≤
          normalization (euclideanInteractionMap order geom D)
            M₀.toEuclideanLin) ∧
      Module.finrank ℝ V.direction =
        (Fintype.card (ModeIndex J order) -
          (Module.finrank ℝ (AdmissibleDirections F order geom) -
            Module.finrank ℝ (VanishingDirections F order geom))) *
        (Fintype.card (ModeIndex J order) -
          (Module.finrank ℝ (AdmissibleDirections F order geom) -
            Module.finrank ℝ (VanishingDirections F order geom)) + 1) / 2 ∧
      (∀ L : Submodule ℝ
          (EuclideanCoefficients J order × EuclideanCoefficients J order),
        (IsCompl (euclideanInteractionMap order geom D).graph L ∧
          IsLagrangian ConformalLagrangianDictionary.omega L ∧
          EuclideanCoordinateDataSpace F order geom ≤ L) ↔
        ∃! M₀ : Matrix (ModeIndex J order) (ModeIndex J order) ℝ,
          M₀ ∈ V ∧ L = normalization
            (euclideanInteractionMap order geom D) M₀.toEuclideanLin) := by
  have hboundary := fun l ↦ boundary_disjoint_regularEnd F (A l).D
  let geom := geometry_of_regularEndCover F S G A hK hcover hdisjoint
  exact HigherCodimensionCoordinateNormalization.exists_coordinate_normalization_affineFamily
    F order (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) geom
      (metricAtOne_geometry_of_regularEndCover
        F S G A hK hcover hdisjoint)
      (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq)
      S.boundary_on_component horder

/-- Every admitted ambient coordinate becomes a genuine `-1` eigenfunction
for each compatible symmetric normalization, with all analytic geometry and
corrected modes built from the selected article ends. -/
theorem exists_correctedModes_coordinate_mem_neg_one_eigenspace
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (order : J → ℕ)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet)

    (horder : ∀ l, 1 ≤ order l) :
    let geom := geometry_of_regularEndCover F S G A hK hcover hdisjoint
    ∃ D : CorrectedModes order geom,
      ∀ (M₀ : EuclideanCoefficients J order →ₗ[ℝ]
          EuclideanCoefficients J order)
        (hM₀ : M₀.IsSymmetric),
        EuclideanCoordinateDataSpace F order geom ≤
          normalization (euclideanInteractionMap order geom D) M₀ →
        ∀ a : AdmissibleDirections F order geom,
          boundaryValueMap order geom (coordinate F order geom a) ∈
            (ConformalPhysicalSpectralRealization.operator
              (fun l ↦ (A l).puncture)
              (fun l ↦ (targetRadius (A l).D)⁻¹)
              geom.standing geom.chart_smooth geom.chart_inverse_smooth
              geom.metric geom.factor geom.conformal geom.factor_smooth
              S.boundary_on_component geom.factor_pos
              (ConformalBoundedAsymptoticSurjectivity.boundaryCompact geom)
              D M₀ hM₀).eigenspace (-1) := by
  have hboundary := fun l ↦ boundary_disjoint_regularEnd F (A l).D
  let geom := geometry_of_regularEndCover F S G A hK hcover hdisjoint
  obtain ⟨D⟩ :=
    RegularEndArticleSmoothPullbackGeometry.correctedModes_nonempty_of_regularEndCover
      (fixedImmersion F) S.smooth G A order S.proper hK hcover hdisjoint
        hboundary S.boundary_on_component
  refine ⟨D, ?_⟩
  intro M₀ hM₀ hcompat a
  exact HigherCodimensionStandardExteriorFBMSSpectral.coordinate_mem_neg_one_eigenspace
    F S order geom
      (metricAtOne_geometry_of_regularEndCover
        F S G A hK hcover hdisjoint)
      horder D M₀ hM₀ hcompat a

/-- At order one, every ambient direction is admissible for the same
constructed article punctures and the literal original pullback metric. -/
theorem admissibleDirections_orderOne_eq_top
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (geom : Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹))
    (hmetric : metricAtOne geom.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) :
    AdmissibleDirections F (fun _ : J ↦ 1) geom = ⊤ := by
  apply top_unique
  intro a _
  apply (HigherCodimensionCoordinateIntrinsicHarmonic.mem_admissibleDirections_iff_hasCoefficients
    F (fun _ : J ↦ 1) geom S.minimal S.smooth hmetric a).mpr
  have hc := finite_smooth_original_coordinate_hasCoefficients G A
    (HigherCodimensionConformalCoordinateHarmonic.ambientLinearFunctional a)
  exact hc

/-- On a nonplanar original surface the three physical coordinate traces are
linearly independent: their actual L² span has dimension three. -/
theorem finrank_coordinateBoundarySpace_orderOne_of_nonplanar
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (geom : Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹))
    (hmetric : metricAtOne geom.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (hnot : ¬ HigherCodimensionCoordinateNonplanarity.ContainedInOriginHyperplane F) :
    Module.finrank ℝ
      (HigherCodimensionCoordinateSpectral.CoordinateBoundarySpace
        F (fun _ : J ↦ 1) geom) = 3 := by
  have h := HigherCodimensionCoordinateNonplanarity.finrank_coordinateBoundarySpace_of_not_contained
    F S (fun _ : J ↦ 1) geom hmetric hnot
  rw [admissibleDirections_orderOne_eq_top F S G A geom hmetric] at h
  simpa using h

/-- Each literal Cartesian coordinate has an admissible representative with
nonzero physical boundary trace on a nonplanar original surface. -/
theorem coordinateTrace_ne_zero_orderOne_of_nonplanar
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (geom : Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹))
    (hmetric : metricAtOne geom.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (hnot : ¬ HigherCodimensionCoordinateNonplanarity.ContainedInOriginHyperplane F)
    (i : Fin 3) :
    ∃ a : AdmissibleDirections F (fun _ : J ↦ 1) geom,
      (coordinate F (fun _ : J ↦ 1) geom a : M → ℝ) = F.immersionCoordinate i ∧
        boundaryValueMap (fun _ : J ↦ 1) geom
          (coordinate F (fun _ : J ↦ 1) geom a) ≠ 0 := by
  let a : AdmissibleDirections F (fun _ : J ↦ 1) geom :=
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ i, by
      rw [admissibleDirections_orderOne_eq_top F S G A geom hmetric]
      trivial⟩
  refine ⟨a, ?_, ?_⟩
  · funext q
    change HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a.1 q =
      F.immersionCoordinate i q
    rw [HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_apply]
    change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (F.toFun q) = F.immersionCoordinate i q
    rw [EuclideanSpace.basisFun_inner]
    rfl
  · apply HigherCodimensionCoordinateNonplanarity.boundaryValue_ne_zero_of_not_contained
      F S (fun _ : J ↦ 1) geom hmetric hnot a
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero i

/-- Build smooth punctures, compact physical geometry and corrected modes
from the original finite article cover. Neither puncture witnesses nor a
cover by their already restricted tails are additional inputs. -/
theorem exists_correctedModes_geometry_of_articleRegularEndCover
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2))
    (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    (order : J → ℕ)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (G l).endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (G l).endSet (G k).endSet) :
    ∃ A : ∀ l, ArticleSmoothPunctureData (G l),
      ∃ geom : Geometry (fun l ↦ (A l).puncture)
          (fun l ↦ (targetRadius (A l).D)⁻¹),
        metricAtOne geom.metric =
          HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F ∧
          Nonempty (CorrectedModes order geom) := by
  obtain ⟨A⟩ := finite_articleSmoothPunctureData_nonempty_of_standardMinimality F S G
  obtain ⟨K', hK', -, hcover'⟩ :=
    RegularEndArticleCompactCover.exists_compact_cover_smoothPunctures
      G A S.proper hK hcover
  have hdisjoint' : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet :=
    fun hlk ↦ RegularEndArticleCompactCover.disjoint_smoothPuncture_ends G A hdisjoint hlk
  let geom := geometry_of_regularEndCover F S G A hK' hcover' hdisjoint'
  refine ⟨A, geom,
    metricAtOne_geometry_of_regularEndCover F S G A hK' hcover' hdisjoint', ?_⟩
  exact RegularEndArticleSmoothPullbackGeometry.correctedModes_nonempty_of_regularEndCover
    (fixedImmersion F) S.smooth G A order S.proper hK' hcover' hdisjoint'
      (fun l ↦ boundary_disjoint_regularEnd F (A l).D) S.boundary_on_component

/-- The nonplanar article geometry, order-one corrected modes, exact rank
three and nonzero traces of all Cartesian coordinates are built together
from the original finite regular-end cover. -/
theorem exists_nonplanar_orderOne_geometry_of_articleRegularEndCover
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3
      (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (G : J → ArticleRegularGraphEnd
      ((fixedImmersion F).transContinuousLinearEquiv modelEquiv))
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (G l).endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (G l).endSet (G k).endSet)
    (hnot : ¬ HigherCodimensionCoordinateNonplanarity.ContainedInOriginHyperplane F) :
    ∃ A : ∀ l, ArticleSmoothPunctureData (G l),
      ∃ geom : Geometry (fun l ↦ (A l).puncture)
          (fun l ↦ (targetRadius (A l).D)⁻¹),
        metricAtOne geom.metric =
          HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F ∧
        Nonempty (CorrectedModes (fun _ : J ↦ 1) geom) ∧
        Module.finrank ℝ (HigherCodimensionCoordinateSpectral.CoordinateBoundarySpace
          F (fun _ : J ↦ 1) geom) = 3 ∧
        ∀ i : Fin 3, ∃ a : AdmissibleDirections F (fun _ : J ↦ 1) geom,
          (coordinate F (fun _ : J ↦ 1) geom a : M → ℝ) = F.immersionCoordinate i ∧
          boundaryValueMap (fun _ : J ↦ 1) geom
            (coordinate F (fun _ : J ↦ 1) geom a) ≠ 0 := by
  obtain ⟨A, geom, hmetric, hmodes⟩ := exists_correctedModes_geometry_of_articleRegularEndCover
    F S G (fun _ : J ↦ 1) hK hcover hdisjoint
  exact ⟨A, geom, hmetric, hmodes,
    finrank_coordinateBoundarySpace_orderOne_of_nonplanar F S G A geom hmetric hnot,
    fun i ↦ coordinateTrace_ne_zero_orderOne_of_nonplanar F S G A geom hmetric hnot i⟩

end SteklovLean.RegularEndArticleStandardSpectral

section AxiomCheck

open SteklovLean.RegularEndArticleStandardSpectral

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.exists_nonplanar_orderOne_geometry_of_articleRegularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonplanar_orderOne_geometry_of_articleRegularEndCover

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.admissibleDirections_orderOne_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissibleDirections_orderOne_eq_top

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.finrank_coordinateBoundarySpace_orderOne_of_nonplanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_coordinateBoundarySpace_orderOne_of_nonplanar

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.coordinateTrace_ne_zero_orderOne_of_nonplanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_ne_zero_orderOne_of_nonplanar

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.exists_correctedModes_geometry_of_articleRegularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_correctedModes_geometry_of_articleRegularEndCover

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.boundary_disjoint_regularEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_disjoint_regularEnd

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.articleSmoothPunctureData_nonempty_of_standardMinimality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms articleSmoothPunctureData_nonempty_of_standardMinimality

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.finite_articleSmoothPunctureData_nonempty_of_standardMinimality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_articleSmoothPunctureData_nonempty_of_standardMinimality

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.metricAtOne_geometry_of_regularEndCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metricAtOne_geometry_of_regularEndCover

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.exists_coordinate_normalization_affineFamily_of_regularEndCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_coordinate_normalization_affineFamily_of_regularEndCover

/-- info: 'SteklovLean.RegularEndArticleStandardSpectral.exists_correctedModes_coordinate_mem_neg_one_eigenspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_correctedModes_coordinate_mem_neg_one_eigenspace

end AxiomCheck
