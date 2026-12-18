module

public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.RiemannianCoordinateLaplacian
public import Mathlib.Geometry.Manifold.Metrizable

@[expose] public section

/-!
# Harmonicity under the conformal compactification metric

The compactified metric is pulled back along the open smooth embedding of the
original surface.  This gives an explicit smooth metric on the original
carrier, conformal to the original metric.  The two-dimensional intrinsic
Laplacian covariance theorem then identifies their harmonic zero sets.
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

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Forget excess differentiability of a smooth metric while retaining the
same pointwise tensor. -/
def metricAtOne
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
  { g with contMDiff := g.contMDiff.of_le (by simp) }

@[simp] theorem metricAtOne_inner
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) (q : M) :
    (metricAtOne g).inner q = g.inner q :=
  rfl

/-- A `C²` scalar on an open subset has, at each point of that subset, a
globally `C²` representative of the same germ.  The cutoff is obtained from
the standard smooth partition-of-unity API for finite-dimensional
second-countable Hausdorff manifolds. -/
theorem exists_global_contMDiff_two_eventuallyEq
    [T2Space M] [SecondCountableTopology M]
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f U)
    {q : M} (hq : q ∈ U) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
      F =ᶠ[𝓝 q] f := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).locallyCompactSpace
  letI : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  letI : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace (𝓡∂ 2) M
  obtain ⟨V, hVopen, hqV, hVU⟩ := normal_exists_closure_subset
    isClosed_singleton hU (singleton_subset_iff.mpr hq)
  obtain ⟨χ, hχone, hχzero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (n := 2) (𝓡∂ 2) isClosed_singleton
      (singleton_subset_iff.mpr
        (hVopen.subset_interior_closure (hqV (mem_singleton q))))
  have hχsupport : tsupport (fun x : M ↦ (χ x : ℝ)) ⊆ closure V := by
    apply closure_minimal
    · intro x hx
      by_contra hxV
      exact hx (hχzero x hxV)
    · exact isClosed_closure
  let F : M → ℝ := fun x ↦ χ x * f x
  have hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxU : x ∈ U := hVU (hχsupport (tsupport_mul_subset_left hx))
    exact χ.contMDiff.contMDiffAt.mul
      (hf.contMDiffAt (hU.mem_nhds hxU))
  refine ⟨F, hF, ?_⟩
  rw [nhdsSet_singleton] at hχone
  filter_upwards [hχone] with x hx
  simp only [F, hx, one_mul]

/-- The restriction of the compactified metric to the original surface,
expressed intrinsically as the pullback through `ofOriginal`. -/
def compactifiedRestrictionMetric
    [Fintype J] [T2Space M] [Nonempty M]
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
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let f : M → Filling (M := M) (J := J) := ofOriginal
  refine
    { inner := metricPullbackInner ghat f
      symm := fun q v w ↦ metricPullbackInner_symm ghat f q v w
      pos := ?_
      isVonNBounded := ?_
      contMDiff := ?_ }
  · intro q v hv
    apply metricPullbackInner_pos ghat f q
    · let e := ofOriginalTangentEquiv p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv q
      have he : (e : TangentSpace (𝓡∂ 2) q →L[ℝ]
          TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) f q :=
        ofOriginalTangentEquiv_coe p R geom.radius_pos geom.target_eq
          geom.source_disjoint hp hpInv q
      rw [← he]
      exact e.injective
    · exact hv
  · intro q
    let e : TangentSpace (𝓡∂ 2) q ≃L[ℝ] Model2 :=
      (trivializationAt Model2 (TangentSpace (𝓡∂ 2)) q).continuousLinearEquivAt
        ℝ q (FiberBundle.mem_baseSet_trivializationAt' q)
    exact isVonNBounded_unit_sublevel_of_equiv e
      (metricPullbackInner ghat f q)
      (fun v hv ↦ metricPullbackInner_pos ghat f q (by
        let ef := ofOriginalTangentEquiv p R geom.radius_pos geom.target_eq
          geom.source_disjoint hp hpInv q
        have hef : (ef : TangentSpace (𝓡∂ 2) q →L[ℝ]
            TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) =
            mfderiv (𝓡∂ 2) (𝓡∂ 2) f q :=
          ofOriginalTangentEquiv_coe p R geom.radius_pos geom.target_eq
            geom.source_disjoint hp hpInv q
        rw [← hef]
        exact ef.injective) v hv)
  · apply contMDiffOn_univ.mp
    apply contMDiffOn_metricPullbackInner ghat f isOpen_univ
    · exact (contMDiff_ofOriginal p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv).of_le (by simp) |>.contMDiffOn
    · simp

/-- The restricted compactified metric is exactly `φ g` on the original
surface. -/
theorem compactifiedRestrictionMetric_inner
    [Fintype J] [T2Space M] [Nonempty M]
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
    (q : M) (v w : TangentSpace (𝓡∂ 2) q) :
    (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
      r ρ data).inner q v w =
      globalConformalMultiplier p data q * g.inner q v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  let e := ofOriginalTangentEquiv p R geom.radius_pos geom.target_eq
    geom.source_disjoint hp hpInv q
  unfold compactifiedRestrictionMetric
  rw [metricPullbackInner_apply]
  change (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data).inner
    (ofOriginal q)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ofOriginal : M → Filling (M := M) (J := J)) q v)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ofOriginal : M → Filling (M := M) (J := J)) q w) = _
  rw [← ofOriginalTangentEquiv_coe p R geom.radius_pos geom.target_eq
    geom.source_disjoint hp hpInv q]
  exact geom.compactifiedMetric_pullback_eq hp hpInv g μ hconformal hμ
    r ρ data q v w

/-- Pointwise conformal covariance of the intrinsic Laplacian for the
restriction of the compactification metric. -/
theorem intrinsicLaplacian_compactifiedRestriction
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
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f)
    {q : M} (hq : (𝓡∂ 2).IsInteriorPoint q) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) f q =
      (globalConformalMultiplier p data q)⁻¹ *
        RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
          (metricAtOne g) f q := by
  apply RiemannianCoordinateLaplacian.intrinsicLaplacianOf_conformal
    (𝓡∂ 2) (metricAtOne g)
      (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
        r ρ data)
      (globalConformalMultiplier p data)
      (fun x ↦ geom.globalConformalMultiplier_pos r ρ data x)
      (fun x v w ↦ by
        simpa using compactifiedRestrictionMetric_inner
          p R geom hp hpInv g μ hconformal hμ r ρ data x v w)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hf hq

/-- A smooth function is harmonic for the original metric exactly when it is
harmonic for the restricted compactification metric. -/
theorem intrinsicLaplacian_compactifiedRestriction_eq_zero_iff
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
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f)
    {q : M} (hq : (𝓡∂ 2).IsInteriorPoint q) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) f q = 0 ↔
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (metricAtOne g) f q = 0 := by
  rw [intrinsicLaplacian_compactifiedRestriction p R geom hp hpInv g μ
    hconformal hμ r ρ data f hf hq, mul_eq_zero]
  exact or_iff_right (inv_ne_zero
    (geom.globalConformalMultiplier_pos r ρ data q).ne')

/-- Local form of conformal invariance of harmonicity.  The scalar is required
to be `C²` only on the open set where harmonicity is being tested. -/
theorem intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open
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
    {q : M} (hqU : q ∈ U) (hq : (𝓡∂ 2).IsInteriorPoint q) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) f q = 0 ↔
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (metricAtOne g) f q = 0 := by
  obtain ⟨F, hF, hFf⟩ :=
    exists_global_contMDiff_two_eventuallyEq hU hf hqU
  have hcompact :=
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq
      (𝓡∂ 2)
      (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
        r ρ data) hF hFf
  have horiginal :=
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq
      (𝓡∂ 2) (metricAtOne g) hF hFf
  rw [← hcompact, ← horiginal]
  exact intrinsicLaplacian_compactifiedRestriction_eq_zero_iff
    p R geom hp hpInv g μ hconformal hμ r ρ data F hF hq

end SteklovLean.FinitePunctureConformalHarmonicity

section AxiomCheck

open SteklovLean.FinitePunctureConformalHarmonicity

/-- info: 'SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsicLaplacian_compactifiedRestriction_eq_zero_iff

/-- info: 'SteklovLean.FinitePunctureConformalHarmonicity.intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open

end AxiomCheck
