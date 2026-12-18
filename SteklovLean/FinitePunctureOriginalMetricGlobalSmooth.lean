module

public import SteklovLean.FinitePunctureOriginalMetricSmooth
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-!
# The original metric as one smooth tensor on the old part of the filling

The original inclusion is an open embedding and a local diffeomorphism.  Its
global inverse on the open old image is therefore smooth.  Pulling the old
metric back by this inverse produces one tensor field on the filling whose
restriction to every old point is exactly `transportedOriginalInner`.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold Filter
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureOriginalMetricGlobalSmooth

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureSmoothEmbedding FinitePunctureMetricTransport
  SmoothRiemannianMetricPullback

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The global open partial homeomorphism from the old surface onto its open
image in the filling. -/
def originalOpenPartialHomeomorph [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    OpenPartialHomeomorph M (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact (isOpenEmbedding_ofOriginal p R hR htarget).toOpenPartialHomeomorph
    (ofOriginal : M → Filling (M := M) (J := J))

@[simp] theorem originalOpenPartialHomeomorph_source [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (originalOpenPartialHomeomorph p R hR htarget).source = Set.univ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

@[simp] theorem originalOpenPartialHomeomorph_target [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (originalOpenPartialHomeomorph p R hR htarget).target =
      Set.range (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

private theorem eventuallyEq_originalInverse_localInverse [Nonempty M]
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
    (originalOpenPartialHomeomorph p R hR htarget).symm =ᶠ[
        𝓝 (ofOriginal q : Filling (M := M) (J := J))]
      ((ofOriginal_isLocalDiffeomorph
        p R hR htarget hdisjoint hp hpInv) q).localInverse := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  let h := (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv) q
  have hrange : Set.range (ofOriginal : M → Filling (M := M) (J := J)) ∈
      𝓝 (ofOriginal q : Filling (M := M) (J := J)) :=
    (isOpenEmbedding_ofOriginal p R hR htarget).isOpen_range.mem_nhds ⟨q, rfl⟩
  filter_upwards [h.localInverse_eventuallyEq_right, hrange] with y hy hyrange
  apply ofOriginal_injective
  calc
    ofOriginal ((originalOpenPartialHomeomorph p R hR htarget).symm y) = y :=
      IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hyrange
    _ = ofOriginal (h.localInverse y) := by
      simpa [Function.comp_apply] using hy.symm

/-- The inverse of the old open embedding is smooth on its whole source. -/
theorem contMDiffOn_originalInverse [Nonempty M]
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
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      (originalOpenPartialHomeomorph p R hR htarget).symm
      (Set.range (ofOriginal : M → Filling (M := M) (J := J))) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  intro y hy
  rcases hy with ⟨q, rfl⟩
  let h := (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv) q
  exact (h.localInverse_contMDiffAt.of_le (by simp)).congr_of_eventuallyEq
    (eventuallyEq_originalInverse_localInverse
      p R hR htarget hdisjoint hp hpInv q) |>.contMDiffWithinAt

/-- One total tensor field whose restriction to the old open image is the
pullback of the original metric by the global inverse.  Its values outside
that image are irrelevant; the patched end formulas are used there. -/
def originalInnerOnFilling [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (y : Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  exact metricPullbackInner g
    (originalOpenPartialHomeomorph p R hR htarget).symm y

/-- The single old-part tensor is smooth on the complete old open image. -/
theorem contMDiffOn_originalInnerOnFilling [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod (modelWithCornersSelf ℝ
        (Model2 →L[ℝ] Model2 →L[ℝ] ℝ))) ∞
      (fun y ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) y
        (originalInnerOnFilling p R hR htarget hdisjoint hp hpInv g y))
      (Set.range (ofOriginal : M → Filling (M := M) (J := J))) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  apply contMDiffOn_metricPullbackInner g
    (originalOpenPartialHomeomorph p R hR htarget).symm
  · exact (isOpenEmbedding_ofOriginal p R hR htarget).isOpen_range
  · exact contMDiffOn_originalInverse p R hR htarget hdisjoint hp hpInv
  · simp

/-- At every old point, the global pullback tensor is literally the earlier
pointwise transported original metric. -/
theorem originalInnerOnFilling_ofOriginal [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    originalInnerOnFilling p R hR htarget hdisjoint hp hpInv g (ofOriginal q) =
      transportedOriginalInner
        p R hR htarget hdisjoint hp hpInv g q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  ext v w
  unfold originalInnerOnFilling
  rw [metricPullbackInner_apply, transportedOriginalInner_apply]
  rw [show (originalOpenPartialHomeomorph p R hR htarget).symm
      (ofOriginal q : Filling (M := M) (J := J)) = q by
    exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _]
  rw [(eventuallyEq_originalInverse_localInverse
    p R hR htarget hdisjoint hp hpInv q).mfderiv_eq]
  rfl

end SteklovLean.FinitePunctureOriginalMetricGlobalSmooth

section AxiomCheck

open SteklovLean.FinitePunctureOriginalMetricGlobalSmooth

/-- info: 'SteklovLean.FinitePunctureOriginalMetricGlobalSmooth.contMDiffOn_originalInnerOnFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_originalInnerOnFilling

/-- info: 'SteklovLean.FinitePunctureOriginalMetricGlobalSmooth.originalInnerOnFilling_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalInnerOnFilling_ofOriginal

end AxiomCheck
