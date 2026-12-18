module

public import SteklovLean.ConformalSmoothNormalTrace

@[expose] public section

/-! # The physical smooth Dirichlet-to-Neumann operator

Compose the geometrically constructed bounded harmonic lift with the actual
outward unit normal derivative for the same metric. Both domain and codomain
are the literal smooth functions on the original boundary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalPhysicalDtN

open ConformalSmoothBoundaryData ConformalBoundedDirichletOperator
open ConformalSmoothNormalTrace FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J] [Nonempty M]

/-- The actual smooth boundary operator, constructed from end geometry. -/
def dtn
    (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    : smoothBoundaryData (M := M) →ₗ[ℝ] smoothBoundaryData (M := M) :=
  (normalTrace g).comp (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos)

/-- Pointwise geometric reading of the constructed operator. -/
theorem dtn_apply
    (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (f : smoothBoundaryData (M := M)) (q : (𝓡∂ 2).boundary M) :
    (dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f).1 q =
      normalDerivative g (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f).1 q := rfl

/-- Every actual bounded smooth harmonic function gives the same DtN
reading from its trace; no choice of extension remains in the result. -/
theorem dtn_trace
    (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (u : boundedHarmonicSpace (metricAtOne g)) :
    dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos (trace (metricAtOne g) u) =
      normalTrace g u := by
  change normalTrace g (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos (trace (metricAtOne g) u)) = _
  rw [boundedLift_trace]

end SteklovLean.ConformalPhysicalDtN

/-- info: 'SteklovLean.ConformalPhysicalDtN.dtn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtN.dtn

/-- info: 'SteklovLean.ConformalPhysicalDtN.dtn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtN.dtn_apply

/-- info: 'SteklovLean.ConformalPhysicalDtN.dtn_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtN.dtn_trace
