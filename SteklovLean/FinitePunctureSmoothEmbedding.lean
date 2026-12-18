module

public import SteklovLean.FinitePunctureSmoothTransitions
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-!
# The original surface is an open smooth submanifold of its filling

The topology construction already makes `ofOriginal` an open embedding.  For
transporting the original metric and differential operators we also need the
smooth statement: in the assembled atlas it is a local diffeomorphism.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Manifold

open scoped ContDiff

namespace SteklovLean.FinitePunctureSmoothEmbedding

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The original surface sits in the filled surface as a smooth local
diffeomorphism.  Its underlying map is the literal sum injection. -/
theorem ofOriginal_isLocalDiffeomorph
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞
      (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  intro q
  let e := chartAt (EuclideanHalfSpace 2) q
  let eFill := liftedOriginalChart p R hR htarget e
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) ∞ M :=
    chart_mem_maximalAtlas q
  have heFillAtlas : eFill ∈ atlas (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) := by
    dsimp [eFill, e]
    rw [← fillingChartedSpace_chartAt_ofOriginal p R hR htarget
      (halfSpaceFilledChart p R hR htarget hdisjoint)
      (puncture_mem_halfSpaceFilledChart_source
        p R hR htarget hdisjoint) q]
    exact chart_mem_atlas _ _
  have heFillMax : eFill ∈ maximalAtlas (𝓡∂ 2) ∞
      (Filling (M := M) (J := J)) :=
    StructureGroupoid.subset_maximalAtlas _ heFillAtlas
  let Φop : OpenPartialHomeomorph M (Filling (M := M) (J := J)) :=
    e.trans eFill.symm
  let Φ : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) M
      (Filling (M := M) (J := J)) ∞ :=
    { toPartialEquiv := Φop.toPartialEquiv
      open_source := Φop.open_source
      open_target := Φop.open_target
      contMDiffOn_toFun :=
        (contMDiffOn_symm_of_mem_maximalAtlas heFillMax).comp
          ((contMDiffOn_of_mem_maximalAtlas heMax).mono inter_subset_left)
          inter_subset_right
      contMDiffOn_invFun :=
        (contMDiffOn_symm_of_mem_maximalAtlas heMax).comp
          ((contMDiffOn_of_mem_maximalAtlas heFillMax).mono inter_subset_left)
          inter_subset_right }
  refine ⟨Φ, ?_, ?_⟩
  · change q ∈ (e.trans eFill.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_chart_source _ q, ?_⟩
    change e q ∈ eFill.symm.source
    rw [OpenPartialHomeomorph.symm_source]
    dsimp [eFill, liftedOriginalChart]
    exact e.map_source (mem_chart_source _ q)
  · intro q' hq'
    change ofOriginal q' = (e.trans eFill.symm) q'
    rw [OpenPartialHomeomorph.trans_apply]
    dsimp [eFill, liftedOriginalChart]
    have hqSource : q' ∈ e.source := by
      change q' ∈ (e.trans eFill.symm).source at hq'
      exact hq'.1
    rw [e.left_inv hqSource]

/-- In particular, the original injection is smooth to every order. -/
theorem contMDiff_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
      (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  exact (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv).contMDiff

/-- The differential of the original inclusion is a continuous linear
equivalence at every original point.  This is the exact transport map needed
to read the old metric as a metric on the open part of the filling. -/
def ofOriginalTangentEquiv
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) q ≃L[ℝ]
      TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  exact (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv).mfderivToContinuousLinearEquiv
      (by simp) q

theorem ofOriginalTangentEquiv_coe
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (ofOriginalTangentEquiv p R hR htarget hdisjoint hp hpInv q :
      TangentSpace (𝓡∂ 2) q →L[ℝ]
        TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (ofOriginal : M → Filling (M := M) (J := J)) q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  exact (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv).mfderivToContinuousLinearEquiv_coe
      (by simp) q

end SteklovLean.FinitePunctureSmoothEmbedding

section AxiomCheck

open SteklovLean.FinitePunctureSmoothEmbedding

/-- info: 'SteklovLean.FinitePunctureSmoothEmbedding.ofOriginal_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofOriginal_isLocalDiffeomorph

/-- info: 'SteklovLean.FinitePunctureSmoothEmbedding.contMDiff_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_ofOriginal

/-- info: 'SteklovLean.FinitePunctureSmoothEmbedding.ofOriginalTangentEquiv_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofOriginalTangentEquiv_coe

end AxiomCheck
