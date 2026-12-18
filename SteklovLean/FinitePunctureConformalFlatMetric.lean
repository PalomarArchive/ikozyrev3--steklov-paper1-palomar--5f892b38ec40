module

public import SteklovLean.FinitePunctureFlatMetric
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SteklovLean.SmoothMapPullbackMetric

@[expose] public section

/-!
# The conformally correct flat tensor in a filled puncture chart

The auxiliary half-space chart used to put the filling in Mathlib's
manifold-with-boundary model sends `x + iy` to `(x, exp y)`.  Pulling back the
ordinary Euclidean metric in those half-space coordinates therefore does not
give `|dz|²`.  The right coordinate map is obtained by following the
half-space chart by the inverse interior chart.  On the filled-chart source it
is literally the original complex filled coordinate, so its pullback metric
is the tensor denoted `|dζ|²` in the paper.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle Manifold RealInnerProductSpace

open scoped ContDiff

namespace SteklovLean.FinitePunctureConformalFlatMetric

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureChartedSpace
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  ComplexHalfSpaceInteriorChart SmoothMapPullbackMetric

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The genuine complex filled coordinate, expressed through the concrete
half-space atlas chart. -/
def complexFilledChartMap
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Filling (M := M) (J := J) → ℂ :=
  complexInteriorChart.symm ∘
    halfSpaceFilledChart p R hR htarget hdisjoint l

/-- On its chart source, the corrected coordinate map is exactly the complex
filled chart, before the auxiliary exponential change of model coordinate. -/
theorem complexFilledChartMap_eq_filledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {x : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R; Filling (M := M) (J := J)}
    (_hx : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    complexFilledChartMap p R hR htarget hdisjoint l x =
      filledChart p R hR htarget hdisjoint l x := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hcomplexSource :
      filledChart p R hR htarget hdisjoint l x ∈ complexInteriorChart.source := by
    rw [complexInteriorChart_source]
    trivial
  change complexInteriorChart.symm
      (complexInteriorChart (filledChart p R hR htarget hdisjoint l x)) = _
  exact complexInteriorChart.left_inv hcomplexSource

/-- On an old point in the end, the corrected coordinate map is the supplied
puncture coordinate `p l`. -/
theorem complexFilledChartMap_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {q : M} (hq : q ∈ (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    complexFilledChartMap p R hR htarget hdisjoint l (ofOriginal q) = p l q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [complexFilledChartMap_eq_filledChart p R hR htarget hdisjoint l
    (by simpa [halfSpaceFilledChart_source, filledChart_source] using
      (show ofOriginal q ∈
        (filledChart p R hR htarget hdisjoint l).source from by
          rw [filledChart_source, range_filledDiskMap_eq p R hR htarget l]
          exact Or.inr ⟨q, hq, rfl⟩))]
  exact filledChart_ofOriginal p R hR htarget hdisjoint l hq

/-- The corrected complex coordinate is smooth on the entire filled-chart
source, including the added centre. -/
theorem contMDiffOn_complexFilledChartMap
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
      (complexFilledChartMap p R hR htarget hdisjoint l)
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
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
  apply (contMDiffOn_complexInteriorChart_symm.of_le (by simp)).comp
    (contMDiffOn_of_mem_maximalAtlas heMax)
  intro x hx
  rw [complexInteriorChart_target]
  exact halfSpaceFilledChart_target_subset_modelInterior
    p R hR htarget hdisjoint l (e.map_source hx)

/-- The differential of the corrected complex coordinate is injective on
the filled-chart source.  This is proved from the actual atlas chart and the
explicit interior diffeomorphism, rather than assumed as a coordinate
nondegeneracy hypothesis. -/
theorem mfderiv_complexFilledChartMap_injective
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
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    Function.Injective (mfderiv (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
      (complexFilledChartMap p R hR htarget hdisjoint l) x) := by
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
  let Φe : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2)
      (Filling (M := M) (J := J)) (EuclideanHalfSpace 2) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas heMax
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas heMax }
  let Φc : PartialDiffeomorph (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
      ℂ (EuclideanHalfSpace 2) ∞ :=
    { toPartialEquiv := complexInteriorChart.toPartialEquiv
      open_source := complexInteriorChart.open_source
      open_target := complexInteriorChart.open_target
      contMDiffOn_toFun := (contMDiff_complexToHalfSpace.of_le (by simp)).contMDiffOn
      contMDiffOn_invFun := contMDiffOn_complexInteriorChart_symm.of_le (by simp) }
  let Φ := Φe.trans Φc.symm
  have hxTarget : e x ∈ complexInteriorChart.target := by
    rw [complexInteriorChart_target]
    exact halfSpaceFilledChart_target_subset_modelInterior
      p R hR htarget hdisjoint l (e.map_source hx)
  have hxΦ : x ∈ Φ.source := ⟨hx, hxTarget⟩
  have hlocal : IsLocalDiffeomorphAt (𝓡∂ 2)
      (modelWithCornersSelf ℝ ℂ) ∞
      (complexFilledChartMap p R hR htarget hdisjoint l) x := by
    refine ⟨Φ, hxΦ, ?_⟩
    intro y hy
    rfl
  exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective

/-- The tensor called `|dζ|²` in the compactification argument. -/
def conformalFlatFilledChartInner
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ :=
  by
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    exact mapPullbackInner (I := 𝓡∂ 2)
      (complexFilledChartMap p R hR htarget hdisjoint l) x

@[simp] theorem conformalFlatFilledChartInner_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (v w : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R hR htarget hdisjoint
      TangentSpace (𝓡∂ 2) x) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    conformalFlatFilledChartInner p R hR htarget hdisjoint l x v w =
      inner ℝ
        (mvfderiv (𝓡∂ 2)
          (complexFilledChartMap p R hR htarget hdisjoint l) x v)
        (mvfderiv (𝓡∂ 2)
          (complexFilledChartMap p R hR htarget hdisjoint l) x w) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  simp [conformalFlatFilledChartInner, mapPullbackInner]

/-- The conformally correct flat tensor is a smooth section on the whole
filled chart, including the new point. -/
theorem contMDiffOn_conformalFlatFilledChartInner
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
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, Model2 →L[ℝ] Model2 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
        (conformalFlatFilledChartInner p R hR htarget hdisjoint l x))
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  simpa only [conformalFlatFilledChartInner] using
    (contMDiffOn_mapPullbackInner (m := (∞ : WithTop ℕ∞))
      (n := (∞ : WithTop ℕ∞))
      (complexFilledChartMap p R hR htarget hdisjoint l)
      (halfSpaceFilledChart p R hR htarget hdisjoint l).open_source
      (contMDiffOn_complexFilledChartMap
        p R hR htarget hdisjoint hp hpInv l) (by simp))

/-- The conformally correct flat tensor is symmetric. -/
theorem conformalFlatFilledChartInner_symm
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ∀ v w, conformalFlatFilledChartInner p R hR htarget hdisjoint l x v w =
      conformalFlatFilledChartInner p R hR htarget hdisjoint l x w v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  intro v w
  rw [conformalFlatFilledChartInner_apply,
    conformalFlatFilledChartInner_apply]
  exact real_inner_comm _ _

/-- The conformally correct flat tensor is positive definite throughout the
filled-chart source. -/
theorem conformalFlatFilledChartInner_pos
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
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ∀ v ≠ 0, 0 < conformalFlatFilledChartInner
      p R hR htarget hdisjoint l x v v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  intro v hv
  rw [conformalFlatFilledChartInner_apply, real_inner_self_pos]
  have hmf := mfderiv_complexFilledChartMap_injective
    p R hR htarget hdisjoint hp hpInv l x hx
  have hmv : Function.Injective (mvfderiv (𝓡∂ 2)
      (complexFilledChartMap p R hR htarget hdisjoint l) x) := by
    intro a b hab
    apply hmf
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (complexFilledChartMap p R hR htarget hdisjoint l x))
          (mfderiv (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
            (complexFilledChartMap p R hR htarget hdisjoint l) x a) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (complexFilledChartMap p R hR htarget hdisjoint l x))
          (mfderiv (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
            (complexFilledChartMap p R hR htarget hdisjoint l) x b) at hab
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (complexFilledChartMap p R hR htarget hdisjoint l x)).injective hab
  simpa using hmv.ne hv

end SteklovLean.FinitePunctureConformalFlatMetric

section AxiomCheck

open SteklovLean.FinitePunctureConformalFlatMetric

/-- info: 'SteklovLean.FinitePunctureConformalFlatMetric.contMDiffOn_conformalFlatFilledChartInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_conformalFlatFilledChartInner

/-- info: 'SteklovLean.FinitePunctureConformalFlatMetric.conformalFlatFilledChartInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalFlatFilledChartInner_pos

end AxiomCheck
