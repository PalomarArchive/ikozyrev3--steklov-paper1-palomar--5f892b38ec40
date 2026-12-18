module

public import SteklovLean.FinitePunctureSmoothTransitions
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-!
# Boundary of a finite conformal puncture filling

Every added puncture is an interior point of the smooth filled surface because
its preferred chart has target in the strict interior of the half-space model.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology ChartedSpace IsManifold
open Manifold
open scoped Manifold

open scoped ContDiff

namespace SteklovLean.FinitePunctureBoundary

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- A newly filled puncture is an interior point, not a new physical boundary
point. -/
theorem puncture_isInteriorPoint
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsInteriorPoint
      (puncture l : Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let e := halfSpaceFilledChart p R hR htarget hdisjoint l
  have heSource : (puncture l : Filling (M := M) (J := J)) ∈ e.source :=
    puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint l
  have heAtlas : e ∈ atlas (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) := by
    dsimp [e]
    rw [← halfSpaceFillingChartedSpace_chartAt_puncture
      p R hR htarget hdisjoint l]
    exact chart_mem_atlas _ _
  apply ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
    (n := (∞ : WithTop ℕ∞)) (by simp) heAtlas heSource).2
  have heTarget : e (puncture l) ∈ e.target := e.map_source heSource
  have hmodel : (𝓡∂ 2) (e (puncture l)) ∈ interior (range (𝓡∂ 2)) := by
    have := halfSpaceFilledChart_target_subset_modelInterior
      p R hR htarget hdisjoint l heTarget
    exact this
  exact e.mem_interior_extend_target heTarget hmodel

/-- The open embedding of the original surface preserves and reflects
interior points for the assembled smooth structure. -/
theorem ofOriginal_isInteriorPoint_iff
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsInteriorPoint (ofOriginal q : Filling (M := M) (J := J)) ↔
      (𝓡∂ 2).IsInteriorPoint q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let e := chartAt (EuclideanHalfSpace 2) q
  let eFill := liftedOriginalChart p R hR htarget e
  have heSource : q ∈ e.source := mem_chart_source _ q
  have heAtlas : e ∈ atlas (EuclideanHalfSpace 2) M := chart_mem_atlas _ q
  have heFillSource : (ofOriginal q : Filling (M := M) (J := J)) ∈ eFill.source := by
    dsimp [eFill, liftedOriginalChart]
    exact ⟨q, heSource, rfl⟩
  have heFillAtlas : eFill ∈ atlas (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) := by
    dsimp [eFill, e]
    rw [← fillingChartedSpace_chartAt_ofOriginal p R hR htarget
      (halfSpaceFilledChart p R hR htarget hdisjoint)
      (puncture_mem_halfSpaceFilledChart_source
        p R hR htarget hdisjoint) q]
    exact chart_mem_atlas _ _
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
      (n := (∞ : WithTop ℕ∞)) (by simp) heFillAtlas heFillSource,
    (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
      (n := (∞ : WithTop ℕ∞)) (by simp) heAtlas heSource]
  simp only [eFill, liftedOriginalChart,
    OpenPartialHomeomorph.lift_openEmbedding_target,
    OpenPartialHomeomorph.extend_target]
  change (𝓡∂ 2) (eFill (ofOriginal q)) ∈
      interior ((𝓡∂ 2).symm ⁻¹' e.target ∩ range (𝓡∂ 2)) ↔
    (𝓡∂ 2) (e q) ∈
      interior ((𝓡∂ 2).symm ⁻¹' e.target ∩ range (𝓡∂ 2))
  have happ : eFill (ofOriginal q) = e q := by
    dsimp [eFill, liftedOriginalChart]
    exact OpenPartialHomeomorph.lift_openEmbedding_apply e
      (isOpenEmbedding_ofOriginal p R hR htarget)
  rw [happ]

/-- Boundary status of every original point is preserved and reflected. -/
theorem ofOriginal_isBoundaryPoint_iff
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsBoundaryPoint (ofOriginal q : Filling (M := M) (J := J)) ↔
      (𝓡∂ 2).IsBoundaryPoint q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    ofOriginal_isInteriorPoint_iff p R hR htarget hdisjoint hp hpInv q]

/-- Exact boundary formula: filling finitely many interior punctures introduces
no new boundary points and removes no old ones. -/
theorem boundary_filling_eq_image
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
    (𝓡∂ 2).boundary (Filling (M := M) (J := J)) =
      ofOriginal '' (𝓡∂ 2).boundary M := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  ext x
  cases x with
  | inl q =>
      change (𝓡∂ 2).IsBoundaryPoint (ofOriginal q) ↔
        ofOriginal q ∈ ofOriginal '' (𝓡∂ 2).boundary M
      rw [ofOriginal_isBoundaryPoint_iff
        p R hR htarget hdisjoint hp hpInv q]
      change (𝓡∂ 2).IsBoundaryPoint q ↔
        ∃ q', (𝓡∂ 2).IsBoundaryPoint q' ∧ ofOriginal q' = ofOriginal q
      constructor
      · intro hq
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q', hq', hqq'⟩
        exact (Sum.inl.inj hqq') ▸ hq'
  | inr l =>
      change (𝓡∂ 2).IsBoundaryPoint (puncture l) ↔
        puncture l ∈ ofOriginal '' (𝓡∂ 2).boundary M
      have hi := puncture_isInteriorPoint
        p R hR htarget hdisjoint hp hpInv l
      rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint]
      constructor
      · intro hni
        exact (hni hi).elim
      · rintro ⟨q, _hq, hq⟩
        intro _hi
        exact Sum.inl_ne_inr
          (show (Sum.inl q : M ⊕ J) = Sum.inr l from hq)

end SteklovLean.FinitePunctureBoundary

section AxiomCheck

open SteklovLean.FinitePunctureBoundary

/-- info: 'SteklovLean.FinitePunctureBoundary.puncture_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms puncture_isInteriorPoint

/-- info: 'SteklovLean.FinitePunctureBoundary.ofOriginal_isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofOriginal_isBoundaryPoint_iff

/-- info: 'SteklovLean.FinitePunctureBoundary.boundary_filling_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_filling_eq_image

end AxiomCheck
