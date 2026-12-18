module

public import SteklovLean.HigherCodimensionConformalCoordinateHarmonic

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Exterior free-boundary minimal surfaces

This is the global geometric package of Definition `def:exterior_FBMS`.
It keeps properness, smoothness, the exact sphere preimage, free-boundary
orthogonality, the exterior side, and the component condition separate from
the coordinate conclusions derived from them.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionConformalExteriorFBMS

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionMinimalCoordinates HigherCodimensionImmersionPullbackMetric HigherCodimensionImmersionLeviCivita
open FullChartAffineWeakJet HigherCodimensionFullChartCenteredBoundaryGeometry
open HigherCodimensionConformalCoordinateHarmonic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- A literal global package of the geometric conditions in the paper's
definition of an exterior free-boundary minimal surface in `EuclideanSpace ℝ (Fin n)`.

The immersion is stored at `C²`, the regularity needed by the current
minimal-surface API, together with a separate `C∞` proof for the same map.
The orthogonality field uses the equivalent conormal formulation: the
immersed surface conormal is orthogonal to the tangent space of the sphere.
No radial identity, sign, harmonic-coordinate equation, or Steklov equation
is a field. -/
structure ExteriorFBMS
    (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) where
  smooth : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e)
    𝓘(ℝ, (AmbientN n)) ∞ F.toFun
  proper : IsProperMap F.toFun
  surface_dim : Module.finrank ℝ E = 2
  minimal : IsMinimalImmersion F surface_dim
  exterior : ∀ p : M, 1 ≤ ‖F.toFun p‖
  sphere_preimage : ∀ p : M,
    ‖F.toFun p‖ = 1 ↔
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M
  freeBoundary_orthogonal :
    ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      ∀ w : (AmbientN n), (inner ℝ (F.toFun p) w : ℝ) = 0 →
        (inner ℝ (ambientDifferential F p
          (conormal F (halfSpaceBasis e) p p)) w : ℝ) = 0
  boundary_on_component : ∀ p : M, ∃ q ∈ connectedComponent p,
    q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M

namespace ExteriorFBMS

variable {F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  (G : ExteriorFBMS e F)

include G

/-- Boundary points map to the unit sphere, extracted from neatness. -/
theorem position_unit {p : M}
    (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    ‖F.toFun p‖ = 1 :=
  (G.sphere_preimage p).mpr hp

/-- The global exterior-image condition gives the local one-sided minimum
used to determine the sign of the outward conormal. -/
theorem centeredExterior_isLocalMinOn {p : M}
    (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    IsLocalMinOn
      (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2)
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0 := by
  apply IsMinOn.localize
  intro y _hy
  change ‖F.toFun (centeredExtChartInv e p 0)‖ ^ 2 ≤
    ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2
  rw [centeredExtChartInv_zero e p, G.position_unit e hp]
  have h := G.exterior (centeredExtChartInv e p y)
  nlinarith [norm_nonneg (F.toFun (centeredExtChartInv e p y))]

/-- The global exterior-FBMS definition implies both conclusions of
`lem:coord_harmonic` for every ambient linear coordinate. -/
theorem linearCoordinate_harmonic_and_freeBoundary (a : (AmbientN n)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
      ⟨g.toRiemannianMetric⟩
    (∀ p : M, CovariantHessian.laplacian
        ((𝓡∂ 2).transContinuousLinearEquiv e)
        (inducedLeviConnection F) (linearCoordinate F a) p = 0) ∧
      ∀ p (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M),
        mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ)
          (linearCoordinate F a) p (conormal F (halfSpaceBasis e) p p) =
            -linearCoordinate F a p := by
  exact HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_harmonic_and_exterior_fullChart
    e F G.surface_dim G.minimal
      (fun p hp ↦ G.position_unit e hp) G.freeBoundary_orthogonal
      (fun p hp ↦ G.centeredExterior_isLocalMinOn e hp) a

end ExteriorFBMS

end SteklovLean.HigherCodimensionConformalExteriorFBMS

/-- info: 'SteklovLean.HigherCodimensionConformalExteriorFBMS.ExteriorFBMS.centeredExterior_isLocalMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalExteriorFBMS.ExteriorFBMS.centeredExterior_isLocalMinOn

/-- info: 'SteklovLean.HigherCodimensionConformalExteriorFBMS.ExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionConformalExteriorFBMS.ExteriorFBMS.linearCoordinate_harmonic_and_freeBoundary
