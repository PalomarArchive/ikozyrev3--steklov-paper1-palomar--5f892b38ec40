module

public import SteklovLean.FinitePunctureMetricTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SteklovLean.SmoothRiemannianMetricPullback

@[expose] public section

/-!
# Local smoothness of the transported original metric

At every point of the old open part of a finite-puncture filling, the inverse
provided by the local-diffeomorphism theorem pulls the original metric back to
a smooth tensor on an actual open neighbourhood in the filled surface.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureOriginalMetricSmooth

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureSmoothEmbedding
  SmoothRiemannianMetricPullback

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Around every old point, the original metric transported by the canonical
local inverse is a smooth bilinear-form section on the inverse's exact open
source. -/
theorem exists_local_smooth_original_metric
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
    ∃ V : Set (Filling (M := M) (J := J)),
      IsOpen V ∧ (ofOriginal q : Filling (M := M) (J := J)) ∈ V ∧
      ∃ A : (y : Filling (M := M) (J := J)) →
          TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ,
        ContMDiffOn (𝓡∂ 2)
          ((𝓡∂ 2).prod (modelWithCornersSelf ℝ
            (Model2 →L[ℝ] Model2 →L[ℝ] ℝ))) ∞
          (fun y ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) y (A y)) V ∧
        A (ofOriginal q) =
          FinitePunctureMetricTransport.transportedOriginalInner
            p R hR htarget hdisjoint hp hpInv g q ∧
        (∀ y ∈ V, ∀ v w, A y v w = A y w v) ∧
        (∀ y ∈ V, ∀ v, v ≠ 0 → 0 < A y v v) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let h := (ofOriginal_isLocalDiffeomorph
    p R hR htarget hdisjoint hp hpInv) q
  refine ⟨h.localInverse.source, h.localInverse.open_source,
    h.localInverse_mem_source, ?_⟩
  refine ⟨fun y ↦ metricPullbackInner g h.localInverse y, ?_, ?_, ?_, ?_⟩
  · apply contMDiffOn_metricPullbackInner g h.localInverse h.localInverse.open_source
      (h.localInverse_contMDiffOn.of_le (by simp))
    simp
  · ext v w
    rw [metricPullbackInner_apply,
      FinitePunctureMetricTransport.transportedOriginalInner_apply]
    rw [h.localInverse_left_inv h.localInverse_mem_target]
    rfl
  · intro y _hy v w
    exact metricPullbackInner_symm g h.localInverse y v w
  · intro y hy v hv
    have hlocal : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
        h.localInverse y :=
      h.localInverse.isLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ hy
    refine metricPullbackInner_pos g h.localInverse y ?_ v hv
    rw [← hlocal.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact hlocal.mfderivToContinuousLinearEquiv (by simp) |>.injective

end SteklovLean.FinitePunctureOriginalMetricSmooth

section AxiomCheck

open SteklovLean.FinitePunctureOriginalMetricSmooth

/-- info: 'SteklovLean.FinitePunctureOriginalMetricSmooth.exists_local_smooth_original_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_local_smooth_original_metric

end AxiomCheck
