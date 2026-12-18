module

public import SteklovLean.FraserSargentImageMinimality
public import SteklovLean.FraserSargentImageFreeBoundary

@[expose] public section

/-! # The literal normalized image is an exterior free-boundary minimal surface

All fields use ambient inclusion, its actual induced metric and conormal,
and the inherited ambient topology. Only numerical parameters and the
Fraser--Sargent boundary root are inputs.
-/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Bundle Manifold Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentImageExteriorFBMS
open FraserSargentImageManifold FraserSargentProperEmbedding FraserSargentLocalThickening
open FraserSargentParametrization
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionChartConormal HigherCodimensionStandardExteriorFBMS
variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T
local notation "F" => inclusionC2Immersion k l s T
local notation "F₀" => exteriorC2Immersion k l s T (Nat.ne_of_gt Fact.out)
  (Nat.ne_of_gt Fact.out) Fact.out

/-- Boundary is the true manifold boundary on both carriers. -/
theorem boundary_iff (y : Surface k l s T) :
    y ∈ (𝓡∂ 2).boundary (Surface k l s T) ↔
      (h).symm y ∈ (𝓡∂ 2).boundary (HalfCylinder T) := by
  change (𝓡∂ 2).IsBoundaryPoint y ↔ (𝓡∂ 2).IsBoundaryPoint ((h).symm y)
  simpa only [(h).apply_symm_apply] using
    SmoothHomeomorphTransport.isBoundaryPoint_iff (h) (𝓡∂ 2) ((h).symm y)

/-- Source position is the literal position vector on the actual ambient range. -/
theorem position_eq (y : Surface k l s T) : (F₀).toFun ((h).symm y) = (F).toFun y :=
  (congrFun (inclusion_eq_comp k l s T) y).symm

/-- The true outward conormal points toward the unit ball with the exact sign. -/
theorem boundary_conormal_eq_neg_position
    (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T)
    (hroot : (k : ℝ) * Real.tanh ((l : ℝ) * T) * Real.tanh ((k : ℝ) * T) = (l : ℝ))
    (y : Surface k l s T) (hy : y ∈ (𝓡∂ 2).boundary (Surface k l s T)) :
    ambientDifferential F y (conormal F standardBasis y y) = -(F).toFun y := by
  rw [FraserSargentImageFreeBoundary.ambientDifferential_conormal_eq,
    ← position_eq k l s T y]
  have hq := (boundary_iff k l s T y).mp hy
  subst s
  exact FraserSargentImmersionBoundaryGeometry.boundary_conormal_eq_neg_position
    k l T (Nat.ne_of_gt Fact.out) Fact.out Fact.out hroot _ hq

/-- Sphere contact is precisely the actual manifold boundary. -/
theorem sphere_preimage_iff_boundary
    (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T) (y : Surface k l s T) :
    ‖(F).toFun y‖ = 1 ↔ y ∈ (𝓡∂ 2).boundary (Surface k l s T) := by
  rw [← position_eq k l s T y, boundary_iff]
  subst s
  exact FraserSargentImmersionBoundaryGeometry.normalized_sphere_preimage_iff_boundary
    k l T Fact.out Fact.out Fact.out _

/-- All points of the actual normalized image lie outside the open unit ball. -/
theorem exterior (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T)
    (y : Surface k l s T) : 1 ≤ ‖(F).toFun y‖ := by
  rw [← position_eq k l s T y]
  subst s
  exact FraserSargentImmersionBoundaryGeometry.normalized_exterior
    k l T Fact.out Fact.out Fact.out _

/-- Actual image geometry assembled from parameters; minimality and free boundary are derived. -/
theorem exteriorFBMS (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T)
    (hroot : (k : ℝ) * Real.tanh ((l : ℝ) * T) * Real.tanh ((k : ℝ) * T) = (l : ℝ)) :
    ExteriorFBMS F where
  smooth := inclusion_contMDiff k l s T
  proper := inclusion_isProperMap k l s T
  surface_dim := by simp
  minimal := FraserSargentImageMinimality.isMinimalImmersion k l s T (by simp)
  exterior := exterior k l s T hscale
  sphere_preimage := sphere_preimage_iff_boundary k l s T hscale
  freeBoundary_orthogonal := by
    intro y hy w hw
    rw [boundary_conormal_eq_neg_position k l s T hscale hroot y hy, inner_neg_left]
    exact neg_eq_zero.mpr hw
  boundary_on_component := FraserSargentImageGeometry.boundary_on_component k l s T

/-- Every true ambient linear coordinate is intrinsically harmonic and has conormal derivative
minus its boundary value. This statement uses inclusion itself, at every boundary point. -/
theorem linearCoordinate_harmonic_and_freeBoundary
    (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T)
    (hroot : (k : ℝ) * Real.tanh ((l : ℝ) * T) * Real.tanh ((k : ℝ) * T) = (l : ℝ))
    (a : AmbientN 4) :
    (∀ y : Surface k l s T,
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F)
        (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a) y = 0) ∧
    ∀ y ∈ (𝓡∂ 2).boundary (Surface k l s T),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a) y
        (conormal F standardBasis y y) =
        -HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a y := by
  let g := HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hh := (exteriorFBMS k l s T hscale hroot).linearCoordinate_harmonic_and_freeBoundary a
  refine ⟨?_, hh.2⟩
  intro y
  rw [HigherCodimensionIntrinsicMinimality.intrinsicLaplacian_eq_induced F
    (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_contMDiff_two F a)]
  exact hh.1 y

/-- The actual metric normal trace used by the physical Steklov operators has the same
free-boundary sign on every ambient coordinate restriction of the image. -/
theorem normalDerivative_linearCoordinate
    (hscale : s = boundaryScale (k : ℝ) (l : ℝ) T)
    (hroot : (k : ℝ) * Real.tanh ((l : ℝ) * T) * Real.tanh ((k : ℝ) * T) = (l : ℝ))
    (a : AmbientN 4) (y : (𝓡∂ 2).boundary (Surface k l s T)) :
    ConformalSmoothNormalTrace.normalDerivative (metric k l s T)
      (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a) y =
      -HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a y.1 := by
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (HigherCodimensionConformalCoordinateHarmonic.linearCoordinate F a) y.1
      (RiemannianChartConormal.conormal (𝓡∂ 2) standardBasis y.1 y.1) = _
  rw [FraserSargentImageFreeBoundary.riemannian_conormal_eq]
  exact (linearCoordinate_harmonic_and_freeBoundary k l s T hscale hroot a).2 y.1 y.2

end SteklovLean.FraserSargentImageExteriorFBMS

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.boundary_iff

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.position_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.position_eq

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.boundary_conormal_eq_neg_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.boundary_conormal_eq_neg_position

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.sphere_preimage_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.sphere_preimage_iff_boundary

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.exterior

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.exteriorFBMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.exteriorFBMS

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary

/-- info: 'SteklovLean.FraserSargentImageExteriorFBMS.normalDerivative_linearCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageExteriorFBMS.normalDerivative_linearCoordinate
