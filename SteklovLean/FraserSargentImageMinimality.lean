module

public import SteklovLean.HigherCodimensionIntrinsicMinimality
public import SteklovLean.FraserSargentMinimality
public import SteklovLean.FraserSargentImageDifferentialTransport

@[expose] public section

/-! # Actual minimality of the ambient Fraser--Sargent image

Harmonicity transports for the literal coordinate restrictions of inclusion.
The converse mean-curvature identity yields actual inclusion minimality.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
open Bundle Manifold Function
open scoped Manifold ContDiff
namespace SteklovLean.FraserSargentImageMinimality
open FraserSargentImageManifold FraserSargentProperEmbedding FraserSargentLocalThickening
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionMinimalCoordinates HigherCodimensionIntrinsicMinimality
open RiemannianCoordinateLaplacian FinitePunctureConformalHarmonicity
variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T
local notation "F" => inclusionC2Immersion k l s T
local notation "F₀" => exteriorC2Immersion k l s T (Nat.ne_of_gt Fact.out)
  (Nat.ne_of_gt Fact.out) Fact.out

/-- The coordinate restrictions are literally the transported parameter coordinates. -/
theorem coordinate_eq_push (i : Fin 4) :
    C2Immersion.immersionCoordinate F i = C2Immersion.immersionCoordinate F₀ i ∘ (h).symm := by
  funext y
  exact congrArg (fun z => z i) (congrFun (inclusion_eq_comp k l s T) y)

/-- Every actual ambient coordinate on the image is intrinsic harmonic, also at its boundary. -/
theorem coordinate_intrinsicLaplacian_eq_zero (i : Fin 4) (y : Surface k l s T) :
    intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne (metric k l s T))
      (C2Immersion.immersionCoordinate F i) y = 0 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hm := FraserSargentMinimality.isMinimalImmersion k l s T
    (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out hE
  have hh := (pointwiseMinimalAt_iff_coordinates_harmonic F₀ hE ((h).symm y)).mp
    (hm ((h).symm y)) i
  rw [coordinate_eq_push, FraserSargentImageDifferentialTransport.intrinsicLaplacian_push_eq
    k l s T (C2Immersion.immersionCoordinate_contMDiff_two F₀ i)]
  exact hh

/-- The mean curvature of the actual inclusion vanishes, not merely that of the parametrization. -/
theorem pointwiseMeanCurvature_eq_zero
    (hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) (y : Surface k l s T) :
    pointwiseMeanCurvature F hE y = 0 :=
  (pointwiseMinimalAt_iff_coordinates_harmonic F hE y).mpr
    (fun i => coordinate_intrinsicLaplacian_eq_zero k l s T i y)

/-- Actual inclusion is a minimal immersion for its genuine induced metric. -/
theorem isMinimalImmersion (hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :
    IsMinimalImmersion F hE :=
  fun y => pointwiseMeanCurvature_eq_zero k l s T hE y

end SteklovLean.FraserSargentImageMinimality

/-- info: 'SteklovLean.FraserSargentImageMinimality.coordinate_eq_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageMinimality.coordinate_eq_push

/-- info: 'SteklovLean.FraserSargentImageMinimality.coordinate_intrinsicLaplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageMinimality.coordinate_intrinsicLaplacian_eq_zero

/-- info: 'SteklovLean.FraserSargentImageMinimality.pointwiseMeanCurvature_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageMinimality.pointwiseMeanCurvature_eq_zero

/-- info: 'SteklovLean.FraserSargentImageMinimality.isMinimalImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageMinimality.isMinimalImmersion
