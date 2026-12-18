module

public import SteklovLean.SmoothMapPullbackMetric
public import SteklovLean.ModelWithCornersVectorDerivative
public import SteklovLean.AtlasChartTangentEquiv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-!
# Smooth flat tensor induced by a half-space chart

An atlas chart into `EuclideanHalfSpace n`, followed by the model inclusion
into Euclidean space, pulls the Euclidean metric back to a smooth bilinear
form on the exact chart source.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Manifold Set IsManifold
open scoped Bundle Manifold ContDiff

namespace SteklovLean.HalfSpaceChartFlatMetric

open SmoothMapPullbackMetric
  ModelWithCornersVectorDerivative
  AtlasChartTangentEquiv

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The ordinary Euclidean coordinate map underlying a half-space chart. -/
def euclideanChartMap (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) :
    M → Model2 := (𝓡∂ 2) ∘ e

/-- A smooth half-space atlas chart gives a smooth Euclidean coordinate map
on its source. -/
theorem contMDiffOn_euclideanChartMap
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ maximalAtlas (𝓡∂ 2) ∞ M) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Model2) ∞
      (euclideanChartMap e) e.source := by
  exact (𝓡∂ 2).contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas he)

set_option backward.isDefEq.respectTransparency false in
/-- In Euclidean coordinates, differentiating an atlas chart and then the
canonical model embedding gives exactly the differential of the chart. -/
theorem mvfderiv_euclideanChartMap_eq_mfderiv
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ maximalAtlas (𝓡∂ 2) ∞ M) (x : M) (hx : x ∈ e.source) :
    mvfderiv (𝓡∂ 2) (euclideanChartMap e) x =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) e x := by
  have heDiff : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x :=
    (contMDiffOn_of_mem_maximalAtlas he x hx).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt (e.open_source.mem_nhds hx)
  have hIDiff : MDifferentiableAt (𝓡∂ 2)
      (modelWithCornersSelf ℝ Model2) (𝓡∂ 2) (e x) :=
    (𝓡∂ 2).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
  rw [euclideanChartMap, mvfderiv, mfderiv_comp x hIDiff heDiff]
  rw [← ContinuousLinearMap.comp_assoc]
  change (mvfderiv (𝓡∂ 2) (𝓡∂ 2) (e x)) ∘L
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e x = _
  rw [mvfderiv_model_eq_id]
  ext v
  rfl

/-- The flat tensor determined by a half-space chart. -/
def flatChartInner (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (p : M) : TangentSpace (𝓡∂ 2) p →L[ℝ]
      TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
  mapPullbackInner (I := 𝓡∂ 2) (euclideanChartMap e) p

@[simp]
theorem flatChartInner_apply
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (p : M)
    (v w : TangentSpace (𝓡∂ 2) p) :
    flatChartInner e p v w =
      inner ℝ (mvfderiv (𝓡∂ 2) (euclideanChartMap e) p v)
        (mvfderiv (𝓡∂ 2) (euclideanChartMap e) p w) :=
  mapPullbackInner_apply _ _ _ _

/-- The chart-induced flat tensor is symmetric on the chart source. -/
theorem flatChartInner_symm
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (x : M) :
    ∀ v w, flatChartInner e x v w = flatChartInner e x w v := by
  intro v w
  rw [flatChartInner_apply, flatChartInner_apply]
  exact real_inner_comm _ _

/-- The chart-induced flat tensor is strictly positive on every nonzero
tangent vector in the chart source. -/
theorem flatChartInner_pos
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ maximalAtlas (𝓡∂ 2) ∞ M) (x : M) (hx : x ∈ e.source) :
    ∀ v ≠ 0, 0 < flatChartInner e x v v := by
  intro v hv
  rw [flatChartInner_apply, mvfderiv_euclideanChartMap_eq_mfderiv e he x hx]
  apply real_inner_self_pos.mpr
  let a := tangentEquivOfChart (𝓡∂ 2) e he x hx (by simp)
  have ha : (a : TangentSpace (𝓡∂ 2) x →L[ℝ]
      TangentSpace (𝓡∂ 2) (e x)) = mfderiv (𝓡∂ 2) (𝓡∂ 2) e x :=
    tangentEquivOfChart_coe (𝓡∂ 2) e he x hx (by simp)
  rw [← ha]
  exact (map_ne_zero_iff a a.injective).mpr hv

/-- The chart-induced flat tensor is a smooth section on the exact chart
source. -/
theorem contMDiffOn_flatChartInner
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ maximalAtlas (𝓡∂ 2) ∞ M) :
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, Model2 →L[ℝ] Model2 →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) p
        (flatChartInner e p)) e.source := by
  apply contMDiffOn_mapPullbackInner (m := (∞ : WithTop ℕ∞))
    (n := (∞ : WithTop ℕ∞)) (euclideanChartMap e) e.open_source
    (contMDiffOn_euclideanChartMap e he)
  simp

end SteklovLean.HalfSpaceChartFlatMetric

section AxiomCheck

open SteklovLean.HalfSpaceChartFlatMetric

/-- info: 'SteklovLean.HalfSpaceChartFlatMetric.contMDiffOn_flatChartInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_flatChartInner

/-- info: 'SteklovLean.HalfSpaceChartFlatMetric.flatChartInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatChartInner_pos

end AxiomCheck
