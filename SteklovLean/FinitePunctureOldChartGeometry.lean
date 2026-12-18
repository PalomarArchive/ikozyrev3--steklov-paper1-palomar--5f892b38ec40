module

public import SteklovLean.FinitePunctureConformalHarmonicity

@[expose] public section

/-!
# Exact geometry of the old charts in a finite puncture filling

The assembled atlas lifts every original chart along `ofOriginal`.  In these
aligned charts the coordinate expression of `ofOriginal` is the identity.
Consequently its manifold derivative, the chart frames, chart targets, and
the globally measurable chart inverses agree literally with their original
counterparts.  These identities are the coordinate input for transporting
the intrinsic Laplacian from the original surface to the old open part of
the filling.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold Filter
open scoped ContDiff Manifold

namespace SteklovLean.FinitePunctureOldChartGeometry

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
  FinitePunctureConformalHarmonicity FinitePunctureConformalMetricOverlap
  FinitePunctureCutoffFamily SmoothRiemannianMetricPullback ClosableManifold

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- In the aligned old charts, the derivative of the old inclusion is the
identity map on the common model tangent space. -/
theorem mfderiv_ofOriginal_eq_id
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    mfderiv (𝓡∂ 2) (𝓡∂ 2)
      (ofOriginal : M → Filling (M := M) (J := J)) q =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) q) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  apply HasMFDerivAt.mfderiv
  refine ⟨(continuous_ofOriginal p R hR).continuousAt, ?_⟩
  have heq : writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) q
      (ofOriginal : M → Filling (M := M) (J := J)) =ᶠ[
        𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) q q)] id := by
    apply Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin q)
    intro z hz
    change extChartAt (𝓡∂ 2) (ofOriginal q)
      (ofOriginal ((extChartAt (𝓡∂ 2) q).symm z)) = z
    rw [extChartAt_coe]
    change (𝓡∂ 2) ((chartAt (EuclideanHalfSpace 2) (ofOriginal q))
      (ofOriginal ((extChartAt (𝓡∂ 2) q).symm z))) = z
    rw [fillingChartedSpace_chartAt_ofOriginal p R hR htarget
      (halfSpaceFilledChart p R hR htarget hdisjoint)
      (puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint) q]
    rw [show (liftedOriginalChart p R hR htarget
        (chartAt (EuclideanHalfSpace 2) q))
        (ofOriginal ((extChartAt (𝓡∂ 2) q).symm z)) =
        (chartAt (EuclideanHalfSpace 2) q)
          ((extChartAt (𝓡∂ 2) q).symm z) by
      exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _]
    exact (extChartAt (𝓡∂ 2) q).right_inv hz
  exact HasFDerivWithinAt.congr_of_eventuallyEq
    (hasFDerivWithinAt_id (𝕜 := ℝ) _ _) heq
      (heq.self_of_nhdsWithin
        (extChartAt_target_subset_range q (mem_extChartAt_target q)))

/-- An old chart frame in the filling is exactly the original chart frame. -/
theorem chartFrame_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (q s : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    chartFrame (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))
      (ofOriginal s) = chartFrame (𝓡∂ 2) q s := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  unfold chartFrame
  rw [tangentCoordChange_def, tangentCoordChange_def]
  congr 1
  · funext z
    change extChartAt (𝓡∂ 2) (ofOriginal s)
        ((extChartAt (𝓡∂ 2) (ofOriginal q)).symm z) =
      extChartAt (𝓡∂ 2) s ((extChartAt (𝓡∂ 2) q).symm z)
    simp only [extChartAt_coe, extChartAt_coe_symm,
      fillingChartedSpace_chartAt_ofOriginal]
    change (𝓡∂ 2) ((liftedOriginalChart p R hR htarget
        (chartAt (EuclideanHalfSpace 2) s))
        (ofOriginal ((chartAt (EuclideanHalfSpace 2) q).symm
          ((𝓡∂ 2).symm z)))) = _
    rw [show (liftedOriginalChart p R hR htarget
        (chartAt (EuclideanHalfSpace 2) s))
        (ofOriginal ((chartAt (EuclideanHalfSpace 2) q).symm
          ((𝓡∂ 2).symm z))) =
        (chartAt (EuclideanHalfSpace 2) s)
          ((chartAt (EuclideanHalfSpace 2) q).symm ((𝓡∂ 2).symm z)) by
      exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _]
    rfl
  · change extChartAt (𝓡∂ 2) (ofOriginal q) (ofOriginal s) =
      extChartAt (𝓡∂ 2) q s
    simp only [extChartAt_coe, fillingChartedSpace_chartAt_ofOriginal]
    change (𝓡∂ 2) ((liftedOriginalChart p R hR htarget
      (chartAt (EuclideanHalfSpace 2) q)) (ofOriginal s)) = _
    rw [show (liftedOriginalChart p R hR htarget
      (chartAt (EuclideanHalfSpace 2) q)) (ofOriginal s) =
      (chartAt (EuclideanHalfSpace 2) q) s by
      exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _]
    rfl

/-- The model target of a lifted old chart is unchanged. -/
theorem extChartAt_target_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (extChartAt (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))).target =
      (extChartAt (𝓡∂ 2) q).target := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  rw [extChartAt_target, extChartAt_target,
    fillingChartedSpace_chartAt_ofOriginal]
  rfl

/-- The measurable totalized inverse of a lifted old chart is the old
totalized inverse followed by `ofOriginal`. -/
theorem chartPull_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    chartPull (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) =
      ofOriginal ∘ chartPull (𝓡∂ 2) q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  funext z
  classical
  unfold chartPull
  rw [extChartAt_target_ofOriginal p R hR htarget hdisjoint q]
  by_cases hz : z ∈ (extChartAt (𝓡∂ 2) q).target
  · simp only [Set.piecewise_eq_of_mem _ _ _ hz, extChartAt_coe_symm,
      fillingChartedSpace_chartAt_ofOriginal, Function.comp_apply]
    rfl
  · simp only [Set.piecewise_eq_of_notMem _ _ _ hz, Function.comp_apply]

/-- The open Euclidean part used by the coordinate Laplacian is unchanged by
lifting an original chart. -/
theorem chartU_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    chartU (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) =
      chartU (𝓡∂ 2) q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  unfold chartU
  rw [extChartAt_target_ofOriginal p R hR htarget hdisjoint q]

/-- If a filled scalar restricts to `u` on the old image, its coordinate
representative in every lifted old chart is literally the coordinate
representative of `u`. -/
theorem chartRep_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (w : Filling (M := M) (J := J) → ℝ) (u : M → ℝ)
    (hwOld : ∀ q, w (ofOriginal q) = u q) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    chartRep (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) w =
      chartRep (𝓡∂ 2) q u := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  unfold chartRep
  rw [chartU_ofOriginal p R hR htarget hdisjoint q,
    chartPull_ofOriginal p R hR htarget hdisjoint q]
  funext z
  by_cases hz : z ∈ chartU (𝓡∂ 2) q
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact hwOld _
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- The explicit pullback metric on the original surface has the same
coordinate bilinear form as the compactified metric at the corresponding old
point.  The derivative factors disappear because the aligned derivative of
`ofOriginal` is the identity. -/
theorem compactifiedRestrictionMetric_inner_eq_filled
    [Fintype J] [T2Space M] [Nonempty M]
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
    (q : M) (v w : TangentSpace (𝓡∂ 2) q) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
      r rho data).inner q v w =
      (geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data).inner
        (ofOriginal q) v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  unfold compactifiedRestrictionMetric
  rw [metricPullbackInner_apply,
    mfderiv_ofOriginal_eq_id p R geom.radius_pos geom.target_eq
      geom.source_disjoint q]
  rfl

/-- The metric-matrix fields in corresponding old and filled charts agree
pointwise on the whole model space. -/
theorem chartMetricOf_compactifiedRestriction_eq_filled
    [Fintype J] [T2Space M] [Nonempty M]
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
    (b : Module.Basis (Fin 2) ℝ Model2) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    RiemannianCoordinateLaplacian.chartMetricOf (𝓡∂ 2)
        (metricAtOne ghat) b (ofOriginal q : Filling (M := M) (J := J)) =
      RiemannianCoordinateLaplacian.chartMetricOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g mu hconformal hmu
          r rho data) b q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  funext z
  ext i j
  unfold RiemannianCoordinateLaplacian.chartMetricOf
  simp only [chartGram_apply]
  have hpoint : (extChartAt (𝓡∂ 2)
      (ofOriginal q : Filling (M := M) (J := J))).symm z =
      ofOriginal ((extChartAt (𝓡∂ 2) q).symm z) := by
    simp only [extChartAt_coe_symm, fillingChartedSpace_chartAt_ofOriginal]
    rfl
  rw [hpoint]
  unfold chartFrameFib
  rw [chartFrame_ofOriginal p R geom.radius_pos geom.target_eq
    geom.source_disjoint hp hpInv q ((extChartAt (𝓡∂ 2) q).symm z)]
  exact (compactifiedRestrictionMetric_inner_eq_filled
    p R geom hp hpInv g mu hconformal hmu r rho data
      ((extChartAt (𝓡∂ 2) q).symm z) _ _).symm

end SteklovLean.FinitePunctureOldChartGeometry

section AxiomCheck

open SteklovLean.FinitePunctureOldChartGeometry

/-- info: 'SteklovLean.FinitePunctureOldChartGeometry.mfderiv_ofOriginal_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mfderiv_ofOriginal_eq_id

/-- info: 'SteklovLean.FinitePunctureOldChartGeometry.chartFrame_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartFrame_ofOriginal

/-- info: 'SteklovLean.FinitePunctureOldChartGeometry.chartMetricOf_compactifiedRestriction_eq_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartMetricOf_compactifiedRestriction_eq_filled

end AxiomCheck
