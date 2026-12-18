module

public import SteklovLean.FinitePunctureOldChartGeometry
public import SteklovLean.FinitePunctureFilledChartHarmonicity

@[expose] public section

/-!
# Harmonicity on the old open part of a finite puncture filling

The compactified metric restricts along `ofOriginal` by literal pullback.
Because the assembled old charts are aligned with the original charts, both
the coordinate metric matrix and the coordinate scalar representative are
identical.  The coordinate formula for the intrinsic Laplacian therefore
transports exactly across `ofOriginal`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Bundle InnerProductSpace Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Laplacian Manifold

namespace SteklovLean.FinitePunctureOldChartHarmonicity

open ClosableManifold RiemannianCoordinateLaplacian
open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureChartedSpace
  FinitePunctureBoundary FinitePunctureCutoffFamily
  FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
  FinitePunctureStandingGeometry FinitePunctureOldChartGeometry
  FinitePunctureOpenCharts FinitePunctureFilledChartHarmonicity
  FinitePunctureOriginalMetricGlobalSmooth

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Exact naturality of the explicit intrinsic Laplacian across the old
inclusion.  This is proved from the coordinate formula, rather than assumed
as a general diffeomorphism-invariance principle. -/
theorem intrinsicLaplacianOf_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (r rho : J → ℝ)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (w : Filling (M := M) (J := J) → ℝ) (u : M → ℝ)
    (hwSmooth :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 w)
    (huSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 u)
    (hwOld : ∀ q, w (ofOriginal q) = u q)
    (q : M) (hq : (𝓡∂ 2).IsInteriorPoint q) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w (ofOriginal q) =
      intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
          r rho data) u q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let z := extChartAt (𝓡∂ 2) q q
  have hzOld : z ∈ chartU (𝓡∂ 2) q :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint (𝓡∂ 2) q q
      (mem_extChartAt_source q)).mpr hq
  have hzFilled : z ∈ chartU (𝓡∂ 2)
      (ofOriginal q : Filling (M := M) (J := J)) := by
    rw [chartU_ofOriginal p R geom.radius_pos geom.target_eq
      geom.source_disjoint q]
    exact hzOld
  have hleftOld : (extChartAt (𝓡∂ 2) q).symm z = q :=
    (extChartAt (𝓡∂ 2) q).left_inv (mem_extChartAt_source q)
  have hleftFilled : (extChartAt (𝓡∂ 2)
      (ofOriginal q : Filling (M := M) (J := J))).symm z = ofOriginal q := by
    simp only [extChartAt_coe_symm, fillingChartedSpace_chartAt_ofOriginal]
    change ofOriginal ((extChartAt (𝓡∂ 2) q).symm z) = ofOriginal q
    rw [hleftOld]
  change intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w (ofOriginal q) =
    intrinsicLaplacianOf (𝓡∂ 2)
      (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
        r rho data) u q
  have hfilled := metricLaplacian_chartRep_eq_intrinsicLaplacianOf
    (𝓡∂ 2) (metricAtOne ghat) b (ofOriginal q) hwSmooth hzFilled
  rw [hleftFilled] at hfilled
  have hold := metricLaplacian_chartRep_eq_intrinsicLaplacianOf
    (𝓡∂ 2)
      (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
        r rho data) b q huSmooth hzOld
  rw [hleftOld] at hold
  rw [← hfilled, ← hold,
    chartMetricOf_compactifiedRestriction_eq_filled
      p R geom hp hpInv g mu hconformal hmu r rho data b q,
    chartRep_ofOriginal p R geom.radius_pos geom.target_eq
      geom.source_disjoint w u hwOld q]

/-- Germ-local naturality of the explicit intrinsic Laplacian across the old
inclusion.  The scalar on the filling is globally `C²`, but its old reading
need only agree with the supplied scalar near the point where the Laplacian
is evaluated. -/
theorem intrinsicLaplacianOf_ofOriginal_of_eventuallyEq
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (r rho : J → ℝ)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (w : Filling (M := M) (J := J) → ℝ) (u : M → ℝ)
    (hwSmooth :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 w)
    (q : M)
    (hwOld : (fun x : M ↦ w (ofOriginal x)) =ᶠ[𝓝 q] u)
    (hq : (𝓡∂ 2).IsInteriorPoint q) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w (ofOriginal q) =
      intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
          r rho data) u q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let uOld : M → ℝ := fun x ↦ w (ofOriginal x)
  have huOld : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 uOld := by
    exact hwSmooth.comp
      ((FinitePunctureSmoothEmbedding.contMDiff_ofOriginal
        p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv).of_le (by simp))
  have htransport := intrinsicLaplacianOf_ofOriginal
    p R geom hp hpInv g mu hconformal hmu r rho data w uOld hwSmooth huOld
      (fun _ ↦ rfl) q hq
  have hcongr := intrinsicLaplacianOf_congr_of_eventuallyEq
    (𝓡∂ 2)
    (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
      r rho data) huOld hwOld
  exact htransport.trans hcongr

/-- A globally `C²` scalar on the old surface has, at each old point, a
globally `C²` filled representative with the same old germ.  No extension
across the punctures is asserted: a smooth cutoff inside the open old image
produces the representative. -/
theorem exists_filled_contMDiff_two_eventuallyEq_of_original
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    ∃ w : Filling (M := M) (J := J) → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 w ∧
        (fun x : M ↦ w (ofOriginal x)) =ᶠ[𝓝 q] f := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  let e := originalOpenPartialHomeomorph
    p R geom.radius_pos geom.target_eq
  let oldScalar : Filling (M := M) (J := J) → ℝ := fun y ↦ f (e.symm y)
  have hold : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 oldScalar
      (Set.range (ofOriginal : M → Filling (M := M) (J := J))) := by
    have hfOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f Set.univ :=
      hf.contMDiffOn
    exact hfOn.comp
      ((contMDiffOn_originalInverse p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv).of_le (by simp))
      (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨w, hw, hweq⟩ := exists_global_contMDiff_two_eventuallyEq
    (isOpenEmbedding_ofOriginal p R geom.radius_pos
      geom.target_eq).isOpen_range hold ⟨q, rfl⟩
  refine ⟨w, hw, ?_⟩
  have hpull := hweq.comp_tendsto
    (continuous_ofOriginal p R geom.radius_pos).continuousAt
  filter_upwards [hpull] with x hx
  change (w ∘ ofOriginal) x = f x
  rw [hx]
  change f (e.symm (ofOriginal x)) = f x
  rw [show e.symm (ofOriginal x) = x by
    exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _]

/-- Physical harmonicity for the original metric gives harmonicity for the
actual compactified metric at every old interior point. -/
theorem intrinsicLaplacian_eq_zero_at_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (r rho : J → ℝ)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (w : Filling (M := M) (J := J) → ℝ) (u : M → ℝ)
    (hwSmooth :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 w)
    (huSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 u)
    (hwOld : ∀ q, w (ofOriginal q) = u q)
    (q : M) (hq : (𝓡∂ 2).IsInteriorPoint q)
    (huHarm : intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q = 0) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
    CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection
        (M := Filling (M := M) (J := J)) (𝓡∂ 2)) w (ofOriginal q) = 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  have hrestricted : intrinsicLaplacianOf (𝓡∂ 2)
      (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
        r rho data) u q = 0 :=
    (intrinsicLaplacian_compactifiedRestriction_eq_zero_iff
      p R geom hp hpInv g mu hconformal hmu r rho data u huSmooth hq).2 huHarm
  have htransport := intrinsicLaplacianOf_ofOriginal
    p R geom hp hpInv g mu hconformal hmu r rho data w u hwSmooth huSmooth
      hwOld q hq
  change intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w
    (ofOriginal q) = 0
  exact htransport.trans hrestricted

/-- A smooth filled representative is harmonic at every interior point of
the compactification when its old restriction is physically harmonic and
all of its filled end readings are flat harmonic. -/
theorem intrinsicLaplacian_eq_zero
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (r rho : J → ℝ)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (w : Filling (M := M) (J := J) → ℝ) (u : M → ℝ)
    (hwSmooth :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (huSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 u)
    (hwOld : ∀ q, w (ofOriginal q) = u q)
    (huHarm : ∀ q, (𝓡∂ 2).IsInteriorPoint q →
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q = 0)
    (v : J → ℂ → ℝ)
    (hv : ∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)))
    (hwRead : ∀ l z, z ∈ ball (0 : ℂ) (R l) →
      w (filledChartInverse p l z) = v l z)
    (x : Filling (M := M) (J := J))
    (hx :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      (𝓡∂ 2).IsInteriorPoint x) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    letI : RiemannianBundle
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
    CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection
        (M := Filling (M := M) (J := J)) (𝓡∂ 2)) w x = 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  letI : RiemannianBundle
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  cases x with
  | inl q =>
      apply intrinsicLaplacian_eq_zero_at_ofOriginal
        p R geom hp hpInv g mu hconformal hmu r rho data w u
          (hwSmooth.of_le (by simp)) huSmooth hwOld q
      · exact (ofOriginal_isInteriorPoint_iff p R geom.radius_pos
          geom.target_eq geom.source_disjoint hp hpInv q).mp hx
      · exact huHarm q ((ofOriginal_isInteriorPoint_iff p R geom.radius_pos
          geom.target_eq geom.source_disjoint hp hpInv q).mp hx)
  | inr l =>
      apply intrinsicLaplacian_eq_zero_on_filledChart
        p R geom hp hpInv g mu hconformal hmu r rho data w hwSmooth
          v hv hwRead l (puncture l)
      have hz : (0 : ℂ) ∈
          (filledChart p R geom.radius_pos geom.target_eq
            geom.source_disjoint l).target := by
        rw [filledChart_target]
        simpa [mem_ball] using geom.radius_pos l
      have hs := (filledChart p R geom.radius_pos geom.target_eq
        geom.source_disjoint l).symm.map_source hz
      rwa [filledChart_symm_zero p R geom.radius_pos geom.target_eq
        geom.source_disjoint l] at hs

end SteklovLean.FinitePunctureOldChartHarmonicity

section AxiomCheck

/-- info: 'SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal

/-- info: 'SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal_of_eventuallyEq

/-- info: 'SteklovLean.FinitePunctureOldChartHarmonicity.exists_filled_contMDiff_two_eventuallyEq_of_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureOldChartHarmonicity.exists_filled_contMDiff_two_eventuallyEq_of_original

/-- info: 'SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureOldChartHarmonicity.intrinsicLaplacian_eq_zero

end AxiomCheck
