module

public import SteklovLean.FinitePunctureConformalHarmonicity
public import SteklovLean.ConformalBoundarySmoothReduction

@[expose] public section

/-! # Conformal harmonicity including physical boundary points

The interior conformal Laplacian identity extends by continuity and density.
Its localized form applies to C² functions on arbitrary open subsets.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Bornology Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureConformalHarmonicity

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureSmoothEmbedding FinitePunctureCutoffFamily
  FinitePunctureConformalMetricOverlap
  FinitePunctureHausdorff FinitePunctureGlobalMetricSmooth
  FinitePunctureGlobalConformalMultiplier
  FinitePunctureStandingGeometry
  SmoothRiemannianMetricPullback PositiveBilinearVonNBounded

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Conformal covariance holds at every original point, including boundary
points, by continuity of the intrinsic Laplacian and density of the interior. -/
theorem intrinsicLaplacian_compactifiedRestriction_all
    [Fintype J] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) (q : M) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) f q =
      (globalConformalMultiplier p data q)⁻¹ *
        RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
          (metricAtOne g) f q := by
  let g1 := metricAtOne g
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdense : Dense ((𝓡∂ 2).interior M) :=
    BoundaryConstantNeighborhood.dense_interior (𝓡∂ 2) b.addHaar b
  have hleft := ConformalBoundarySmoothReduction.continuous_intrinsicLaplacianOf
    (𝓡∂ 2) (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
      r ρ data) hf
  have hright := (geom.contMDiff_globalConformalMultiplier r ρ hp data).continuous.inv₀
    (fun x ↦ (geom.globalConformalMultiplier_pos r ρ data x).ne')
  have hright' := hright.mul
    (ConformalBoundarySmoothReduction.continuous_intrinsicLaplacianOf
      (𝓡∂ 2) (metricAtOne g) hf)
  have heq := Set.EqOn.closure
    (fun x (hx : x ∈ (𝓡∂ 2).interior M) ↦
      intrinsicLaplacian_compactifiedRestriction p R geom hp hpInv g μ
        hconformal hμ r ρ data f hf hx) hleft hright'
  rw [hdense.closure_eq] at heq
  exact heq (mem_univ q)

/-- Harmonicity equivalence on any open set, without excluding its physical
boundary points and without assuming smoothness outside that open set. -/
theorem intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open_all
    [Fintype J] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    {U : Set M} (hU : IsOpen U) (f : M → ℝ)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f U)
    {q : M} (hqU : q ∈ U) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) f q = 0 ↔
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (metricAtOne g) f q = 0 := by
  obtain ⟨F, hF, hFf⟩ := exists_global_contMDiff_two_eventuallyEq hU hf hqU
  have hcompact :=
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq
      (𝓡∂ 2) (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
        r ρ data) hF hFf
  have horiginal :=
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq
      (𝓡∂ 2) (metricAtOne g) hF hFf
  rw [← hcompact, ← horiginal,
    intrinsicLaplacian_compactifiedRestriction_all p R geom hp hpInv g μ
      hconformal hμ r ρ data F hF q, mul_eq_zero]
  exact or_iff_right (inv_ne_zero
    (geom.globalConformalMultiplier_pos r ρ data q).ne')

end SteklovLean.FinitePunctureConformalHarmonicity

/-- info: 'SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_all

/-- info: 'SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open_all

