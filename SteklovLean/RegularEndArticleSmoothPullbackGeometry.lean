module

public import SteklovLean.RegularEndArticlePunctureMetric
public import SteklovLean.RegularEndFinitePunctureCompactness
public import SteklovLean.ConformalArticleCorrectedModes
public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.ConformalPhysicalInteractionMap

@[expose] public section

/-!
# Smooth analytic geometry from the article's regular graph ends

This file assembles the finite-puncture `Geometry` directly from the smooth
puncture charts already constructed for article regular ends.  It avoids the
stronger intrinsic-end package and, in particular, does not assume decay of
all mixed derivatives of a cylindrical metric factor.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.RegularEndArticleSmoothPullbackGeometry

open ConformalArticleAsymptoticExtraction
open ConformalArticleCorrectedModes
open ConformalPhysicalInteractionMap
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureStandingGeometry
open ImmersionCoordinates ImmersionPullbackMetric
open IndependentEndBoundaryCoordinates
open RegularEndArticleCarrier RegularEndArticlePunctureMetric
open RegularEndFinitePunctureCompactness RegularEndGraph
open RegularEndConformalEmbedding
open RegularEndSmoothConformalEnd

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The puncture factor in the convention used by the compactification API. -/
def factor
    {F : C2Immersion (M := M) (𝓡∂ 2)}
    {G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv)}
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    J → ℂ → ℝ :=
  fun l ↦ compactificationFactor (A l)

/-- Smooth article punctures are conformal for the smooth metric induced by
the original immersion in the literal standard model. -/
theorem isConformalPunctureMetric
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    IsConformalPunctureMetric (fun l ↦ (A l).puncture)
      (smoothPullbackContMDiffRiemannianMetric F hF) (factor A) := by
  intro l q hq v w
  exact finite_standard_smoothMetric_inner_eq_inverseFactor_mul
    F hF G A l q hq v w

/-- Assemble the analytic compactification geometry from already selected
smooth article punctures and their global standing decomposition. -/
def geometry
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (standing : StandingEndGeometry
      (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹)) :
    Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) where
  standing := standing
  chart_smooth := fun l ↦ by
    simpa using (A l).puncture_smooth
  chart_inverse_smooth := fun l ↦ by
    simpa using (A l).puncture_inv_smooth
  metric := smoothPullbackContMDiffRiemannianMetric F hF
  factor := factor A
  conformal := isConformalPunctureMetric F hF G A
  factor_smooth := fun l ↦ by
    rw [← standing.target_eq l]
    exact compactificationFactor_smooth (A l)
  factor_pos := fun l z hz ↦ by
    apply compactificationFactor_pos (A l) z
    rw [standing.target_eq l]
    exact hz

/-- The metric underlying the assembled geometry is exactly the induced
`C¹` metric of the original immersion. -/
theorem metricAtOne_geometry
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (standing : StandingEndGeometry
      (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹)) :
    metricAtOne (geometry F hF G A standing).metric =
      pullbackContMDiffRiemannianMetric F := by
  exact smoothPullbackContMDiffRiemannianMetric_to_one F hF

/-- Properness and a finite regular-end cover construct the standing
geometry internally; the analytic geometry is then a conclusion. -/
def geometry_of_regularEndCover
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hproper : IsProperMap F.toFun)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet)
    (hboundary : ∀ l,
      Disjoint ((𝓡∂ 2).boundary M) (A l).D.endSet) :
    Geometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) :=
  geometry F hF G A
    (standingEndGeometry_of_articleRegularEndCover
      G A hproper hK hcover hdisjoint hboundary)

/-- The geometry built from the finite article-end cover constructs all
corrected principal modes. -/
theorem correctedModes_nonempty_of_regularEndCover
    (F : C2Immersion (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (G : J → ArticleRegularGraphEnd
      (F.transContinuousLinearEquiv modelEquiv))
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (order : J → ℕ)
    (hproper : IsProperMap F.toFun)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet)
    (hboundary : ∀ l,
      Disjoint ((𝓡∂ 2).boundary M) (A l).D.endSet)
    (hcomponent : ∀ p : M, ∃ q ∈ connectedComponent p,
      q ∈ (𝓡∂ 2).boundary M) :
    Nonempty (CorrectedModes order
      (geometry_of_regularEndCover F hF G A hproper hK hcover
        hdisjoint hboundary)) := by
  let standing := standingEndGeometry_of_articleRegularEndCover
    G A hproper hK hcover hdisjoint hboundary
  exact ConformalArticleCorrectedModes.exists_correctedModes
    order (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹)
      standing
      (fun l ↦ by simpa using (A l).puncture_smooth)
      (fun l ↦ by simpa using (A l).puncture_inv_smooth)
      hcomponent
      (smoothPullbackContMDiffRiemannianMetric F hF)
      (factor A) (isConformalPunctureMetric F hF G A)
      (fun l ↦ by
        rw [← standing.target_eq l]
        exact compactificationFactor_smooth (A l))
      (fun l z hz ↦ by
        apply compactificationFactor_pos (A l) z
        rw [standing.target_eq l]
        exact hz)

end SteklovLean.RegularEndArticleSmoothPullbackGeometry

section AxiomCheck

open SteklovLean.RegularEndArticleSmoothPullbackGeometry

/-- info: 'SteklovLean.RegularEndArticleSmoothPullbackGeometry.isConformalPunctureMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isConformalPunctureMetric

/-- info: 'SteklovLean.RegularEndArticleSmoothPullbackGeometry.geometry_of_regularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geometry_of_regularEndCover

/-- info: 'SteklovLean.RegularEndArticleSmoothPullbackGeometry.correctedModes_nonempty_of_regularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correctedModes_nonempty_of_regularEndCover

end AxiomCheck
