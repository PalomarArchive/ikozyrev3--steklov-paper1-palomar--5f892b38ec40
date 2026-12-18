module

public import SteklovLean.FinitePunctureConformalFlatMetric

@[expose] public section

/-!
# Smoothness of the complex filled chart

The finite-puncture atlas is modeled on the half-space, but the natural end
coordinate is complex-valued.  This file records that the underlying complex
filled partial homeomorphism is smooth in both directions.
-/

noncomputable section

set_option linter.style.haveILetI false

open Metric Set Topology ChartedSpace IsManifold Manifold
open scoped ContDiff Manifold Topology

namespace SteklovLean.FinitePunctureFilledComplexSmooth

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions FinitePunctureConformalFlatMetric
  ComplexHalfSpaceInteriorChart

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The natural complex filled chart is smooth on its source. -/
theorem contMDiffOn_filledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (filledChart p R hR htarget hdisjoint l)
      (filledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  have h := contMDiffOn_complexFilledChartMap
    p R hR htarget hdisjoint hp hpInv l
  rw [halfSpaceFilledChart_source] at h
  exact h.congr (fun x hx ↦
    (complexFilledChartMap_eq_filledChart
      p R hR htarget hdisjoint l (by
        rwa [halfSpaceFilledChart_source])).symm)

/-- The inverse of the natural complex filled chart is smooth on its open
disk target. -/
theorem contMDiffOn_filledChart_symm
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (filledChart p R hR htarget hdisjoint l).symm
      (filledChart p R hR htarget hdisjoint l).target := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let e := halfSpaceFilledChart p R hR htarget hdisjoint l
  have heAtlas : e ∈ atlas (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) := by
    dsimp [e]
    rw [← halfSpaceFillingChartedSpace_chartAt_puncture
      p R hR htarget hdisjoint l]
    exact chart_mem_atlas _ _
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) ∞
      (Filling (M := M) (J := J)) :=
    StructureGroupoid.subset_maximalAtlas _ heAtlas
  have hcomp : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (e.symm ∘ complexInteriorChart)
      (filledChart p R hR htarget hdisjoint l).target := by
    apply (contMDiffOn_symm_of_mem_maximalAtlas heMax).comp
      (contMDiff_complexToHalfSpace.of_le (by simp)).contMDiffOn
    intro z hz
    change complexInteriorChart z ∈ e.target
    change complexInteriorChart z ∈
      ((filledChart p R hR htarget hdisjoint l).trans
        complexInteriorChart).target
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨complexInteriorChart.map_source (by simp), ?_⟩
    simpa using hz
  refine hcomp.congr ?_
  intro z hz
  change (filledChart p R hR htarget hdisjoint l).symm z =
    e.symm (complexInteriorChart z)
  have hy : (filledChart p R hR htarget hdisjoint l).symm z ∈ e.source := by
    change (filledChart p R hR htarget hdisjoint l).symm z ∈
      ((filledChart p R hR htarget hdisjoint l).trans
        complexInteriorChart).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(filledChart p R hR htarget hdisjoint l).symm.map_source hz,
      by simp⟩
  have hleft := e.left_inv hy
  have hright := (filledChart p R hR htarget hdisjoint l).right_inv hz
  rw [← hleft]
  congr 1
  change complexInteriorChart
    (filledChart p R hR htarget hdisjoint l
      ((filledChart p R hR htarget hdisjoint l).symm z)) =
      complexInteriorChart z
  rw [hright]

end SteklovLean.FinitePunctureFilledComplexSmooth

section AxiomCheck

open SteklovLean.FinitePunctureFilledComplexSmooth

/-- info: 'SteklovLean.FinitePunctureFilledComplexSmooth.contMDiffOn_filledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_filledChart

/-- info: 'SteklovLean.FinitePunctureFilledComplexSmooth.contMDiffOn_filledChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_filledChart_symm

end AxiomCheck
