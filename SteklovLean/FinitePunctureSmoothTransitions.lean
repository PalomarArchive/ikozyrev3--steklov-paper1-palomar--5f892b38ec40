module

public import SteklovLean.FinitePunctureHalfSpaceCharts

@[expose] public section

/-!
# Smooth transitions for a finite conformal puncture filling

The old/new transition is identified on its exact source with
`complexToHalfSpace ∘ p_l ∘ e⁻¹`.  Consequently it is smooth whenever the
original puncture coordinate `p_l` is smooth.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology ChartedSpace IsManifold
open Manifold
open scoped Manifold

open scoped ContDiff

namespace SteklovLean.FinitePunctureSmoothTransitions

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureChartedSpace
  FinitePunctureHalfSpaceCharts ComplexHalfSpaceInteriorChart

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem oldNew_source_data
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {x : EuclideanHalfSpace 2},
      x ∈ ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l).source →
      x ∈ e.target ∧ e.symm x ∈ (p l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hxTarget : x ∈ e.target := by
    simpa [liftedOriginalChart] using hx.1
  have hxNew : ofOriginal (e.symm x) ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
    simpa [liftedOriginalChart] using hx.2
  rw [halfSpaceFilledChart_source, filledChart_source,
    range_filledDiskMap_eq p R hR htarget l] at hxNew
  rcases hxNew with hxPuncture | ⟨q, hq, hqeq⟩
  · simp [puncture, ofOriginal] at hxPuncture
  · have : e.symm x = q := Sum.inl.inj hqeq.symm
    exact ⟨hxTarget, this ▸ hq⟩

private theorem oldNew_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {x : EuclideanHalfSpace 2},
      x ∈ ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l).source →
      ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l) x =
        complexToHalfSpace (p l (e.symm x)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro x hx
  have hdata := oldNew_source_data p R hR htarget hdisjoint e l hx
  rw [OpenPartialHomeomorph.trans_apply]
  change halfSpaceFilledChart p R hR htarget hdisjoint l
    (ofOriginal (e.symm x)) = _
  rw [halfSpaceFilledChart, modeledFilledChart,
    OpenPartialHomeomorph.trans_apply,
    filledChart_ofOriginal p R hR htarget hdisjoint l hdata.2]
  rfl

/-- Smoothness of every old/new transition follows from smoothness of the
original conformal puncture coordinate. -/
theorem contMDiffOn_oldNewTransition
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
      halfSpaceFilledChart p R hR htarget hdisjoint l
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ t t.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
    halfSpaceFilledChart p R hR htarget hdisjoint l
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) ∞ M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have heInv : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas heMax
  have hpe : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l ∘ e.symm) t.source :=
    (hp l).comp (heInv.mono (fun x hx ↦
      (oldNew_source_data p R hR htarget hdisjoint e l hx).1))
      (fun x hx ↦ (oldNew_source_data p R hR htarget hdisjoint e l hx).2)
  have hcomp : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      (complexToHalfSpace ∘ p l ∘ e.symm) t.source :=
    (contMDiff_complexToHalfSpace.of_le (by simp)).comp_contMDiffOn hpe
  apply hcomp.congr
  intro x hx
  simpa only [Function.comp_apply] using
    oldNew_apply p R hR htarget hdisjoint e l hx

private theorem newOld_source_data
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {y : EuclideanHalfSpace 2},
      y ∈ ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e).source →
      y ∈ complexInteriorChart.target ∧
        complexInteriorChart.symm y ∈ (p l).target ∧
          (p l).symm (complexInteriorChart.symm y) ∈ e.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hyNewTarget : y ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).target := hy.1
  have hyModel : y ∈ complexInteriorChart.target := by
    rw [complexInteriorChart_target]
    exact halfSpaceFilledChart_target_subset_modelInterior
      p R hR htarget hdisjoint l hyNewTarget
  have hzBall : complexInteriorChart.symm y ∈ ball (0 : ℂ) (R l) := by
    rw [halfSpaceFilledChart, modeledFilledChart,
      OpenPartialHomeomorph.trans_target] at hyNewTarget
    rw [filledChart_target] at hyNewTarget
    exact hyNewTarget.2
  have hOld :
      (halfSpaceFilledChart p R hR htarget hdisjoint l).symm y ∈
        ofOriginal '' e.source := by
    simpa [liftedOriginalChart] using hy.2
  have hFilledOld :
      (filledChart p R hR htarget hdisjoint l).symm
          (complexInteriorChart.symm y) ∈ ofOriginal '' e.source := by
    simpa [halfSpaceFilledChart, modeledFilledChart,
      OpenPartialHomeomorph.coe_trans_symm] using hOld
  have hz0 : complexInteriorChart.symm y ≠ 0 := by
    intro hz0
    rw [hz0, filledChart_symm_zero] at hFilledOld
    rcases hFilledOld with ⟨q, _hq, hq⟩
    simp [puncture, ofOriginal] at hq
  have hzTarget : complexInteriorChart.symm y ∈ (p l).target := by
    rw [htarget l]
    exact ⟨hzBall, hz0⟩
  rw [filledChart_symm_ne_zero p R hR htarget hdisjoint l hzBall hz0]
    at hFilledOld
  rcases hFilledOld with ⟨q, hq, hqeq⟩
  have hpEq : (p l).symm (complexInteriorChart.symm y) = q :=
    Sum.inl.inj hqeq.symm
  exact ⟨hyModel, hzTarget, hpEq ▸ hq⟩

private theorem newOld_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {y : EuclideanHalfSpace 2},
      y ∈ ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e).source →
      ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e) y =
        e ((p l).symm (complexInteriorChart.symm y)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro y hy
  have hdata := newOld_source_data p R hR htarget hdisjoint e l hy
  rw [OpenPartialHomeomorph.trans_apply]
  have hzBall : complexInteriorChart.symm y ∈ ball (0 : ℂ) (R l) := by
    rw [htarget l] at hdata
    exact hdata.2.1.1
  have hz0 : complexInteriorChart.symm y ≠ 0 := by
    rw [htarget l] at hdata
    exact hdata.2.1.2
  simp only [halfSpaceFilledChart, modeledFilledChart,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  rw [filledChart_symm_ne_zero p R hR htarget hdisjoint l hzBall hz0]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _

/-- Smoothness of every new/old transition follows from smoothness of the
inverse original conformal puncture coordinate. -/
theorem contMDiffOn_newOldTransition
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
      liftedOriginalChart p R hR htarget e
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ t t.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
    liftedOriginalChart p R hR htarget e
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) ∞ M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have heFwd : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas heMax
  have hmodel : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      complexInteriorChart.symm t.source :=
    (contMDiffOn_complexInteriorChart_symm.of_le (by simp)).mono (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).1)
  have hpModel : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      ((p l).symm ∘ complexInteriorChart.symm) t.source :=
    (hpInv l).comp hmodel (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).2.1)
  have hcomp : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      (e ∘ (p l).symm ∘ complexInteriorChart.symm) t.source :=
    heFwd.comp hpModel (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).2.2)
  apply hcomp.congr
  intro y hy
  simpa only [Function.comp_apply] using
    newOld_apply p R hR htarget hdisjoint e l hy

/-- A finite family of genuine smooth puncture coordinates produces a smooth
half-space manifold structure on the filled carrier. No transition-map
hypotheses remain in this theorem. -/
theorem halfSpaceFillingIsManifold_of_smoothPunctureCharts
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
    IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply halfSpaceFillingIsManifold_of_contMDiffOn_transitions
    p R hR htarget hdisjoint
  · intro e he l
    exact contMDiffOn_oldNewTransition
      p R hR htarget hdisjoint hp e he l
  · intro l e he
    exact contMDiffOn_newOldTransition
      p R hR htarget hdisjoint hpInv e he l

end SteklovLean.FinitePunctureSmoothTransitions

section AxiomCheck

open SteklovLean.FinitePunctureSmoothTransitions

/-- info: 'SteklovLean.FinitePunctureSmoothTransitions.contMDiffOn_oldNewTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_oldNewTransition

/-- info: 'SteklovLean.FinitePunctureSmoothTransitions.contMDiffOn_newOldTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_newOldTransition

/-- info: 'SteklovLean.FinitePunctureSmoothTransitions.halfSpaceFillingIsManifold_of_smoothPunctureCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFillingIsManifold_of_smoothPunctureCharts

end AxiomCheck
