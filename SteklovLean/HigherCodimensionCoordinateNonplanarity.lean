module

public import SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral

@[expose] public section

/-! # Geometric nonplanarity and physical coordinate traces

The physical Cauchy uniqueness theorem identifies a vanishing admissible
coordinate trace with containment of the original immersion in the matching
linear hyperplane. This works in arbitrary ambient dimension and uses the
literal standard exterior free-boundary surface.
-/
noncomputable section
open Manifold Set
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.HigherCodimensionCoordinateNonplanarity
open FinitePunctureConformalHarmonicity ConformalVariableOrderAsymptoticData
open ConformalArticleAsymptoticExtraction HigherCodimensionImmersionCoordinates
open HigherCodimensionAdmissibleCoordinates HigherCodimensionCoordinateTransversality
open HigherCodimensionCoordinateSpectral HigherCodimensionStandardExteriorFBMS
open HigherCodimensionConformalCoordinateHarmonic

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Geometric containment in a proper linear hyperplane through the origin.
In ambient dimension three this is containment in a plane through the origin. -/
def ContainedInOriginHyperplane (F : C2Immersion n (M := M) (𝓡∂ 2)) : Prop :=
  ∃ a : AmbientN n, a ≠ 0 ∧ Set.range F.toFun ⊆ {z | inner ℝ a z = 0}

/-- Zero in the actual physical L² trace space is equivalent to pointwise
vanishing of the matching ambient linear coordinate on the original surface. -/
theorem boundaryValue_eq_zero_iff_inner_eq_zero
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (a : AdmissibleDirections F order G) :
    boundaryValueMap order G (coordinate F order G a) = 0 ↔
      ∀ q : M, inner ℝ a.1 (F.toFun q) = 0 := by
  constructor
  · intro htrace
    have hz := coordinate_eq_zero_of_boundaryValueMap_eq_zero F order G hmetric
      (fun q hq ↦ S.boundaryPointData q hq)
      (fun q hq ↦ S.boundaryPointData_outwardConormal q hq)
      S.boundary_on_component a htrace
    intro q
    have h := congrArg (fun u : HarmonicSpace order G ↦ (u : M → ℝ) q) hz
    simpa only [coordinate_coe, linearCoordinate_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply] using h
  · intro hinner
    have hz : coordinate F order G a = 0 := by
      apply Subtype.ext
      funext q
      simpa only [coordinate_coe, linearCoordinate_apply, ZeroMemClass.coe_zero,
        Pi.zero_apply] using hinner q
    rw [hz, map_zero]

/-- Every nonzero admitted direction has nonzero physical trace when the
surface lies in no proper linear hyperplane. -/
theorem boundaryValue_ne_zero_of_not_contained
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (hnot : ¬ ContainedInOriginHyperplane F)
    (a : AdmissibleDirections F order G) (ha : a.1 ≠ 0) :
    boundaryValueMap order G (coordinate F order G a) ≠ 0 := by
  intro hzero
  have hinner := (boundaryValue_eq_zero_iff_inner_eq_zero F S order G hmetric a).mp hzero
  apply hnot
  refine ⟨a.1, ha, ?_⟩
  rintro z ⟨q, rfl⟩
  exact hinner q

/-- Nonplanarity eliminates all identically vanishing admitted directions. -/
theorem vanishingDirections_eq_bot_of_not_contained
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (hnot : ¬ ContainedInOriginHyperplane F) :
    VanishingDirections F order G = ⊥ := by
  ext a
  rw [mem_vanishingDirections_iff, Submodule.mem_bot]
  constructor
  · intro hz
    have ha : a.1 = 0 := by
      by_contra ha
      apply hnot
      refine ⟨a.1, ha, ?_⟩
      rintro z ⟨q, rfl⟩
      change inner ℝ a.1 (F.toFun q) = 0
      simpa only [linearCoordinate_apply, Pi.zero_apply] using congrFun hz q
    exact Subtype.ext ha
  · intro ha
    subst a
    exact map_zero (ambientLinearCoordinates F)

/-- The physical coordinate-trace rank equals the full admitted-direction
rank on a surface contained in no proper origin hyperplane. -/
theorem finrank_coordinateBoundarySpace_of_not_contained
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (S : ExteriorFBMS F)
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
    (hnot : ¬ ContainedInOriginHyperplane F) :
    Module.finrank ℝ (CoordinateBoundarySpace F order G) =
      Module.finrank ℝ (AdmissibleDirections F order G) := by
  have h := finrank_coordinateBoundarySpace F order G hmetric
    (fun q hq ↦ S.boundaryPointData q hq)
    (fun q hq ↦ S.boundaryPointData_outwardConormal q hq) S.boundary_on_component
  rw [vanishingDirections_eq_bot_of_not_contained F order G hnot] at h
  simpa using h

end SteklovLean.HigherCodimensionCoordinateNonplanarity

/-- info: 'SteklovLean.HigherCodimensionCoordinateNonplanarity.boundaryValue_eq_zero_iff_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNonplanarity.boundaryValue_eq_zero_iff_inner_eq_zero

/-- info: 'SteklovLean.HigherCodimensionCoordinateNonplanarity.boundaryValue_ne_zero_of_not_contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNonplanarity.boundaryValue_ne_zero_of_not_contained

/-- info: 'SteklovLean.HigherCodimensionCoordinateNonplanarity.vanishingDirections_eq_bot_of_not_contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNonplanarity.vanishingDirections_eq_bot_of_not_contained

/-- info: 'SteklovLean.HigherCodimensionCoordinateNonplanarity.finrank_coordinateBoundarySpace_of_not_contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNonplanarity.finrank_coordinateBoundarySpace_of_not_contained
