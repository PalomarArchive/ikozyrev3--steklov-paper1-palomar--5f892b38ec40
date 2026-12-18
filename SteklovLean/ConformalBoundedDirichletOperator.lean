module

public import SteklovLean.ConformalSmoothBoundaryData
public import SteklovLean.ConformalArticleHarmonicDecomposition

@[expose] public section

/-! # The linear bounded Dirichlet operator on actual boundary data

Trace is a bijective linear map from the literal bounded smooth harmonic
functions to coordinate-smooth functions on the physical boundary. Its
inverse is constructed from the already proved geometric Dirichlet solver.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalBoundedDirichletOperator

open ConformalSmoothBoundaryData ConformalSmoothHarmonicSpace
open ConformalSmoothBoundaryExtension ConformalDirichletModelTransport
open ConformalVariableOrderPunctureAdmissibility ConformalGlobalAdmissibleSpace
open ConformalPaperF1 FinitePunctureStandingGeometry FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The subspace of globally bounded scalar functions. No topology or
operator norm on this vector space is asserted here. -/
def boundedScalars : Submodule ℝ (M → ℝ) where
  carrier := {u | ∃ C : ℝ, ∀ q, |u q| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun q ↦ ?_⟩
    exact (abs_add_le (u q) (v q)).trans (add_le_add (hC q) (hD q))
  smul_mem' := by
    rintro a u ⟨C, hC⟩
    refine ⟨|a| * C, fun q ↦ ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
      mul_le_mul_of_nonneg_left (hC q) (abs_nonneg a)

/-- The actual bounded smooth harmonic functions for the supplied metric. -/
def boundedHarmonicSpace
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2)) (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    Submodule ℝ (M → ℝ) :=
  smoothHarmonicSubmodule (𝓡∂ 2) g ⊓ boundedScalars

/-- Physical pointwise trace, valued in actual smooth boundary functions. -/
def trace
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2)) (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    boundedHarmonicSpace g →ₗ[ℝ] (smoothBoundaryData (M := M)) where
  toFun u := ⟨boundaryRestriction (𝓡∂ 2) u.1, boundaryRestriction_mem u.property.1.1⟩
  map_add' u v := by apply Subtype.ext; rfl
  map_smul' a u := by apply Subtype.ext; rfl

@[simp] theorem trace_apply
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2)) (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : boundedHarmonicSpace g) (q : (𝓡∂ 2).boundary M) :
    ((trace g u : smoothBoundaryData) : ((𝓡∂ 2).boundary M) → ℝ) q = u.1 q.1 := rfl

variable {J : Type*} [Fintype J] [Nonempty M]

/-- Trace bijectivity is derived from the actual geometric bounded
Dirichlet theorem. It is not an assumed analytic input. -/
theorem trace_bijective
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
    : Function.Bijective (trace (metricAtOne g)) := by
  constructor
  · intro u v huv
    have hdata := ConformalDirichletModelTransport.isSmoothBoundaryData_of_contMDiff
      (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) trans_refl_eq.symm u.property.1.1
    obtain ⟨w, _hw, huniq⟩ := ConformalArticleHarmonicDecomposition.existsUnique_bounded_solution
      (fun _ : J ↦ 0) p R geom hp hpInv hcomponent g μ hconformal hμ hμpos u.1 hdata
    have hu : u.1 = w := huniq u.1
      ⟨u.property.1.1, u.property.1.2, (fun _ _ ↦ rfl), u.property.2⟩
    have hv : v.1 = w := huniq v.1
      ⟨v.property.1.1, v.property.1.2, by
        intro q hq
        exact (congrArg (fun f : smoothBoundaryData (M := M) ↦ f.1 ⟨q, hq⟩) huv).symm,
        v.property.2⟩
    exact Subtype.ext (hu.trans hv.symm)
  · intro f
    obtain ⟨u, hu, _huniq⟩ := ConformalArticleHarmonicDecomposition.existsUnique_bounded_solution
      (fun _ : J ↦ 0) p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
      (zeroExtension f.1) f.property
    refine ⟨⟨u, ⟨hu.1, hu.2.1⟩, hu.2.2.2⟩, ?_⟩
    apply Subtype.ext
    funext q
    exact (hu.2.2.1 q.2).trans (zeroExtension_at_boundary f.1 q)

/-- The genuine trace is a linear equivalence. The geometry is used only to
prove its bijectivity, via the constructed bounded Dirichlet solution. -/
def traceLinearEquiv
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
    : boundedHarmonicSpace (metricAtOne g) ≃ₗ[ℝ] (smoothBoundaryData (M := M)) :=
  LinearEquiv.ofBijective (trace (metricAtOne g))
    (trace_bijective p R geom hp hpInv hcomponent g μ hconformal hμ hμpos)

/-- The bounded Dirichlet lift as a linear operator on the actual smooth
boundary-data carrier. "Bounded" refers to its harmonic values. -/
def boundedLift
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
    : (smoothBoundaryData (M := M)) →ₗ[ℝ] boundedHarmonicSpace (metricAtOne g) :=
  (traceLinearEquiv p R geom hp hpInv hcomponent g μ hconformal hμ hμpos).symm.toLinearMap

/-- The lift is a right inverse of the literal physical trace. -/
theorem trace_boundedLift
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
    (f : smoothBoundaryData (M := M)) :
    trace (metricAtOne g)
      (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f) = f :=
  (traceLinearEquiv p R geom hp hpInv hcomponent g μ hconformal hμ hμpos).apply_symm_apply f

/-- The lift also recovers every bounded smooth harmonic function from
its physical trace, making the inverse independent of extension choices. -/
theorem boundedLift_trace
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
    boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
      (trace (metricAtOne g) u) = u :=
  (traceLinearEquiv p R geom hp hpInv hcomponent g μ hconformal hμ hμpos).symm_apply_apply u

/-- Every lifted field has zero principal coefficients for every finite
choice of end orders; the operator itself does not depend on those orders. -/
theorem boundedLift_hasCoefficients_zero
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
    (order : J → ℕ) (f : smoothBoundaryData (M := M)) :
    HasCoefficients order R (chartReadings p
      (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f).1) 0 :=
  ConformalArticleDirichletLift.hasCoefficients_zero_of_bounded order R p _
    (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f).property.2

end SteklovLean.ConformalBoundedDirichletOperator

/-- info: 'SteklovLean.ConformalBoundedDirichletOperator.trace_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedDirichletOperator.trace_bijective

/-- info: 'SteklovLean.ConformalBoundedDirichletOperator.boundedLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedDirichletOperator.boundedLift

/-- info: 'SteklovLean.ConformalBoundedDirichletOperator.trace_boundedLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedDirichletOperator.trace_boundedLift
