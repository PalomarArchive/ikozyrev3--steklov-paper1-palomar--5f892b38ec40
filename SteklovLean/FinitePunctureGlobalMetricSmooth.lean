module

public import SteklovLean.FinitePunctureSupportCap
public import SteklovLean.FinitePunctureOriginalMetricGlobalSmooth
public import SteklovLean.PositiveBilinearVonNBounded

@[expose] public section

/-!
# Global smoothness of the patched compactification tensor

The filled end charts cover the cutoff support caps.  Their finite union is
closed by the end-at-infinity theorem.  On its open complement, the global
patched tensor is exactly the pullback of the original metric by the smooth
global inverse of the old open embedding.  These open pieces prove global
`C∞` smoothness.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold Filter
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureGlobalMetricSmooth

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureMetricTransport
  FinitePunctureCutoffFamily FinitePunctureGlobalMetric
  FinitePunctureConformalMetricOverlap
  FinitePuncturePatchedMetric FinitePunctureConformalFlatMetric
  FinitePunctureSupportCap FinitePunctureHausdorff
  FinitePunctureOriginalMetricGlobalSmooth
  PositiveBilinearVonNBounded

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Off the cutoff caps, the global tensor is the one smooth pullback tensor
on the old open image. -/
theorem globalPatchedInner_eq_originalInnerOnFilling_of_notMem_totalSupportCap
    [Nonempty M]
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
    (μ : J → ℂ → ℝ) (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (x : Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∉ totalSupportCap p R r ρ data) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data x =
      originalInnerOnFilling
        p R hR htarget hdisjoint hp hpInv g x := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  rcases exists_eq_ofOriginal_of_notMem_totalSupportCap
    p R r ρ data x hx with ⟨q, rfl⟩
  rw [globalPatchedInner_eq_transported_of_notMem_totalSupportCap
    p R hR htarget hdisjoint hp hpInv g μ r ρ data q hx]
  exact (originalInnerOnFilling_ofOriginal
    p R hR htarget hdisjoint hp hpInv g q).symm

/-- The assembled tensor is a globally smooth bilinear-form section on the
filled surface.  Hausdorffness, and hence closedness of the caps, is derived
from `PuncturesLieAtInfinity`. -/
theorem contMDiff_globalPatchedInner
    [Fintype J] [T2Space M] [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiff (𝓡∂ 2)
      ((𝓡∂ 2).prod (modelWithCornersSelf ℝ
        (Model2 →L[ℝ] Model2 →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
        (globalPatchedInner p R hR htarget hdisjoint hp hpInv
          g μ r ρ data x)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  have hclosed : IsClosed (totalSupportCap p R r ρ data) :=
    isClosed_totalSupportCap_of_puncturesLieAtInfinity
      p R r ρ hR htarget hdisjoint hinfinity data
  have hopen : IsOpen (totalSupportCap p R r ρ data)ᶜ := hclosed.isOpen_compl
  intro x
  by_cases hx : x ∈ totalSupportCap p R r ρ data
  · rcases mem_iUnion.1 hx with ⟨l, hxl⟩
    have hxChart : x ∈
        (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
      rw [halfSpaceFilledChart_source]
      exact range_filledSupportMap_subset_filledChart_source
        p R r ρ hR htarget hdisjoint data l hxl
    exact (contMDiffOn_globalPatchedInner_filledChart
      p R hR htarget hdisjoint hp hpInv g μ hconformal hμ r ρ data l).contMDiffAt
        ((halfSpaceFilledChart p R hR htarget hdisjoint l).open_source.mem_nhds
          hxChart)
  · have hxCompl : x ∈ (totalSupportCap p R r ρ data)ᶜ := by simpa
    have hcomplSubset : (totalSupportCap p R r ρ data)ᶜ ⊆
        Set.range (ofOriginal : M → Filling (M := M) (J := J)) := by
      intro y hy
      rcases exists_eq_ofOriginal_of_notMem_totalSupportCap
        p R r ρ data y (by simpa using hy) with ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    have hOldOn := (contMDiffOn_originalInnerOnFilling
      p R hR htarget hdisjoint hp hpInv g).mono hcomplSubset
    have hOldAt := hOldOn.contMDiffAt (hopen.mem_nhds hxCompl)
    apply hOldAt.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hxCompl] with y hy
    rw [globalPatchedInner_eq_originalInnerOnFilling_of_notMem_totalSupportCap
      p R hR htarget hdisjoint hp hpInv g μ r ρ data y (by simpa using hy)]

/-- The assembled tensor is symmetric at every filled point. -/
theorem globalPatchedInner_symm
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
    (μ : J → ℂ → ℝ) (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (x : Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ∀ v w, globalPatchedInner
      p R hR htarget hdisjoint hp hpInv g μ r ρ data x v w =
      globalPatchedInner
        p R hR htarget hdisjoint hp hpInv g μ r ρ data x w v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  cases x with
  | inl q =>
      intro v w
      change oldGlobalInner
        p R hR htarget hdisjoint hp hpInv g μ r ρ data q v w =
        oldGlobalInner
          p R hR htarget hdisjoint hp hpInv g μ r ρ data q w v
      by_cases hactive : ∃ l, IsActiveEnd p data q l
      · rw [oldGlobalInner, dite_eq_left hactive]
        let l := Classical.choose hactive
        exact patchedFilledChartInner_symm
          p R hR htarget hdisjoint (data l).χ (μ l) l (Sum.inl q) v w
      · rw [oldGlobalInner, dite_eq_right hactive]
        exact transportedOriginalInner_symm
          p R hR htarget hdisjoint hp hpInv g q v w
  | inr l =>
      intro v w
      change patchedFilledChartInner
          p R hR htarget hdisjoint (data l).χ (μ l) l (Sum.inr l) v w =
        patchedFilledChartInner
          p R hR htarget hdisjoint (data l).χ (μ l) l (Sum.inr l) w v
      exact patchedFilledChartInner_symm
        p R hR htarget hdisjoint (data l).χ (μ l) l (Sum.inr l) v w

/-- The assembled tensor is strictly positive at every filled point. -/
theorem globalPatchedInner_pos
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
    (μ : J → ℂ → ℝ) (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (x : Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ∀ v, v ≠ 0 → 0 < globalPatchedInner
      p R hR htarget hdisjoint hp hpInv g μ r ρ data x v v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  cases x with
  | inl q =>
      intro v hv
      change 0 < oldGlobalInner
        p R hR htarget hdisjoint hp hpInv g μ r ρ data q v v
      by_cases hactive : ∃ l, IsActiveEnd p data q l
      · rw [oldGlobalInner, dite_eq_left hactive]
        change 0 < patchedFilledChartInner
          p R hR htarget hdisjoint
            (data (Classical.choose hactive)).χ
            (μ (Classical.choose hactive)) (Classical.choose hactive)
            (Sum.inl q) v v
        rw [patchedFilledChartInner_apply]
        let l := Classical.choose hactive
        have hl := Classical.choose_spec hactive
        have hxChart := ofOriginal_mem_halfSpaceFilledChart_source
          p R hR htarget hdisjoint l hl.1
        exact mul_pos
          ((data l).patched_pos _
            (complexFilledChartMap_mem_ball
              p R hR htarget hdisjoint l hxChart))
          (conformalFlatFilledChartInner_pos
            p R hR htarget hdisjoint hp hpInv l (Sum.inl q) hxChart v hv)
      · rw [oldGlobalInner, dite_eq_right hactive]
        exact transportedOriginalInner_pos
          p R hR htarget hdisjoint hp hpInv g q v hv
  | inr l =>
      intro v hv
      change 0 < patchedFilledChartInner
        p R hR htarget hdisjoint (data l).χ (μ l) l (Sum.inr l) v v
      rw [patchedFilledChartInner_apply]
      have hxChart := puncture_mem_halfSpaceFilledChart_source
        p R hR htarget hdisjoint l
      exact mul_pos
        ((data l).patched_pos _
          (complexFilledChartMap_mem_ball
            p R hR htarget hdisjoint l hxChart))
        (conformalFlatFilledChartInner_pos
          p R hR htarget hdisjoint hp hpInv l (Sum.inr l) hxChart v hv)

/-- The unit sublevel of the assembled tensor is von Neumann bounded in each
tangent fibre.  This follows from positivity and finite dimensionality. -/
theorem globalPatchedInner_isVonNBounded
    [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (x : Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) :=
      t2Space_filling p R hR htarget hdisjoint hinfinity
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    Bornology.IsVonNBounded ℝ {v : TangentSpace (𝓡∂ 2) x |
      globalPatchedInner
        p R hR htarget hdisjoint hp hpInv g μ r ρ data x v v < 1} := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) :=
    t2Space_filling p R hR htarget hdisjoint hinfinity
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let e : TangentSpace (𝓡∂ 2) x ≃L[ℝ] Model2 :=
    (trivializationAt Model2 (TangentSpace (𝓡∂ 2)) x).continuousLinearEquivAt
      ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)
  exact isVonNBounded_unit_sublevel_of_equiv
    (V := TangentSpace (𝓡∂ 2) x) (F := Model2) e
    (globalPatchedInner
      p R hR htarget hdisjoint hp hpInv g μ r ρ data x)
    (globalPatchedInner_pos
      p R hR htarget hdisjoint hp hpInv g μ r ρ data x)

/-- The actual smooth Riemannian metric on the compactified surface. -/
def globalPatchedRiemannianMetric
    [Fintype J] [T2Space M] [Nonempty M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) :=
      t2Space_filling p R hR htarget hdisjoint hinfinity
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) :=
    t2Space_filling p R hR htarget hdisjoint hinfinity
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  exact
    { inner := globalPatchedInner
        p R hR htarget hdisjoint hp hpInv g μ r ρ data
      symm := globalPatchedInner_symm
        p R hR htarget hdisjoint hp hpInv g μ r ρ data
      pos := globalPatchedInner_pos
        p R hR htarget hdisjoint hp hpInv g μ r ρ data
      isVonNBounded := globalPatchedInner_isVonNBounded
        p R hR htarget hdisjoint hinfinity hp hpInv g μ r ρ data
      contMDiff := contMDiff_globalPatchedInner
        p R hR htarget hdisjoint hinfinity hp hpInv
          g μ hconformal hμ r ρ data }

end SteklovLean.FinitePunctureGlobalMetricSmooth

section AxiomCheck

open SteklovLean.FinitePunctureGlobalMetricSmooth

/-- info: 'SteklovLean.FinitePunctureGlobalMetricSmooth.contMDiff_globalPatchedInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_globalPatchedInner

/-- info: 'SteklovLean.FinitePunctureGlobalMetricSmooth.globalPatchedRiemannianMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globalPatchedRiemannianMetric

end AxiomCheck
