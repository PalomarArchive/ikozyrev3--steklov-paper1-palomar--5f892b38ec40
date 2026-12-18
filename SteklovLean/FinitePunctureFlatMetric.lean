module

public import SteklovLean.FinitePunctureSmoothEmbedding
public import SteklovLean.AtlasChartTangentEquiv
public import SteklovLean.HalfSpaceChartFlatMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-!
# The flat metric in a filled puncture chart

The differential of a preferred filled chart identifies each tangent fiber
in its source with the Euclidean model.  Pulling back the Euclidean inner
product gives the flat tensor used near the added puncture.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle Manifold RealInnerProductSpace

open scoped ContDiff

namespace SteklovLean.FinitePunctureFlatMetric

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions AtlasChartTangentEquiv
  HalfSpaceChartFlatMetric

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The tangent fiber of the half-space model is definitionally the ambient
Euclidean model, recorded as a continuous linear equivalence. -/
def halfSpaceTangentModelEquiv (y : EuclideanHalfSpace 2) :
    TangentSpace (𝓡∂ 2) y ≃L[ℝ] Model2 where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tangent coordinates supplied by a preferred filled puncture chart. -/
def filledChartTangentEquiv
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) x ≃L[ℝ] Model2 := by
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
  exact (tangentEquivOfChart (𝓡∂ 2) e heMax x hx (by simp)).trans
    (halfSpaceTangentModelEquiv (e x))

/-- The Euclidean metric pulled back by a preferred filled chart. -/
def flatFilledChartInner
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  let a := filledChartTangentEquiv p R hR htarget hdisjoint hp hpInv l x hx
  exact (a.symm.arrowCongr
    (a.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
      (innerSL ℝ : Model2 →L[ℝ] Model2 →L[ℝ] ℝ)

theorem flatFilledChartInner_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source)
    (v w : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R hR htarget hdisjoint
      TangentSpace (𝓡∂ 2) x) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    flatFilledChartInner p R hR htarget hdisjoint hp hpInv l x hx v w =
      inner ℝ
        (filledChartTangentEquiv p R hR htarget hdisjoint hp hpInv l x hx v)
        (filledChartTangentEquiv p R hR htarget hdisjoint hp hpInv l x hx w) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  rfl

theorem flatFilledChartInner_symm
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ∀ v w, flatFilledChartInner p R hR htarget hdisjoint hp hpInv l x hx v w =
      flatFilledChartInner p R hR htarget hdisjoint hp hpInv l x hx w v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  intro v w
  rw [flatFilledChartInner_apply, flatFilledChartInner_apply]
  exact real_inner_comm _ _

theorem flatFilledChartInner_pos
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ∀ v ≠ 0, 0 < flatFilledChartInner
      p R hR htarget hdisjoint hp hpInv l x hx v v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  intro v hv
  rw [flatFilledChartInner_apply]
  exact real_inner_self_pos.mpr (by
    simpa using
      (filledChartTangentEquiv p R hR htarget hdisjoint hp hpInv l x hx).injective.ne hv)

/-- The chart-defined flat metric tensor is a `C∞` section on every filled
puncture chart source. -/
theorem contMDiffOn_halfSpaceFilledChart_flatInner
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
    let e := halfSpaceFilledChart p R hR htarget hdisjoint l
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, Model2 →L[ℝ] Model2 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
        (flatChartInner e x)) e.source := by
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
  exact contMDiffOn_flatChartInner e heMax

/-- The smooth flat tensor used in a filled puncture chart is symmetric. -/
theorem halfSpaceFilledChart_flatInner_symm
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
    let e := halfSpaceFilledChart p R hR htarget hdisjoint l
    ∀ x (v w : TangentSpace (𝓡∂ 2) x),
      flatChartInner e x v w = flatChartInner e x w v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  dsimp only
  intro x v w
  exact HalfSpaceChartFlatMetric.flatChartInner_symm
    (halfSpaceFilledChart p R hR htarget hdisjoint l) x v w

/-- The smooth flat tensor used in a filled puncture chart is positive
definite throughout its source. -/
theorem halfSpaceFilledChart_flatInner_pos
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
    let e := halfSpaceFilledChart p R hR htarget hdisjoint l
    ∀ x, x ∈ e.source → ∀ v ≠ 0, 0 < flatChartInner e x v v := by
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
  exact fun x hx ↦ flatChartInner_pos e heMax x hx

end SteklovLean.FinitePunctureFlatMetric

section AxiomCheck

open SteklovLean.FinitePunctureFlatMetric

/-- info: 'SteklovLean.FinitePunctureFlatMetric.flatFilledChartInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatFilledChartInner_pos

/-- info: 'SteklovLean.FinitePunctureFlatMetric.contMDiffOn_halfSpaceFilledChart_flatInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_halfSpaceFilledChart_flatInner

/-- info: 'SteklovLean.FinitePunctureFlatMetric.halfSpaceFilledChart_flatInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFilledChart_flatInner_pos

end AxiomCheck
