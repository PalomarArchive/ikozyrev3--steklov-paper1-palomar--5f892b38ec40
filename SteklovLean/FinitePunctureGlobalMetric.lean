module

public import SteklovLean.FinitePunctureCutoffFamily
public import SteklovLean.FinitePuncturePatchedMetric

@[expose] public section

/-!
# The global tensor underlying conformal puncture filling

This file makes the pointwise global choice used in the metric
compactification.  On an old point lying in an active cutoff support it uses
the corresponding patched end tensor; on every other old point it uses the
transported original metric; and at a new puncture it uses the tensor of that
filled end.  Disjointness of the end charts makes the active end unique.

The main theorem identifies this single global tensor with the previously
constructed patched tensor on the whole source of every filled end chart.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureGlobalMetric

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions FinitePunctureMetricTransport
  FinitePunctureConformalMetricOverlap FinitePuncturePatchedMetric
  FinitePunctureCutoffFamily

abbrev Model2 := FinitePunctureConformalFlatMetric.Model2

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The cutoff of end `l` is active at the old point `q`. -/
def IsActiveEnd (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (q : M) (l : J) : Prop :=
  q ∈ (p l).source ∧ p l q ∈ tsupport (data l).χ

/-- At most one end can be active at an old point. -/
theorem isActiveEnd_unique
    (p : J → OpenPartialHomeomorph M ℂ)
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    {q : M} {l k : J} (hl : IsActiveEnd p data q l)
    (hk : IsActiveEnd p data q k) : l = k := by
  by_contra hlk
  exact Set.disjoint_left.1 (hdisjoint hlk) hl.1 hk.1

/-- Tensor used at an old point: patched on an active cutoff support and
transported from the original metric elsewhere. -/
def oldGlobalInner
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
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) →L[ℝ]
      TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) →L[ℝ] ℝ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  classical
  exact if h : ∃ l, IsActiveEnd p data q l then
    patchedFilledChartInner p R hR htarget hdisjoint
      (data (Classical.choose h)).χ (μ (Classical.choose h))
      (Classical.choose h) (ofOriginal q)
  else transportedOriginalInner p R hR htarget hdisjoint hp hpInv g q

/-- One tensor field on the entire filled carrier. -/
def globalPatchedInner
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
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  cases x with
  | inl q => exact oldGlobalInner p R hR htarget hdisjoint hp hpInv g μ r ρ data q
  | inr l =>
    exact patchedFilledChartInner p R hR htarget hdisjoint
      (data l).χ (μ l) l (puncture l)

@[simp] theorem globalPatchedInner_puncture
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
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data (puncture l) =
      patchedFilledChartInner p R hR htarget hdisjoint
        (data l).χ (μ l) l (puncture l) := by
  rfl

/-- On an active old end, the global tensor is the corresponding local
patched tensor. -/
theorem globalPatchedInner_ofOriginal_of_active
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
    (l : J) (q : M) (hactive : IsActiveEnd p data q l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) =
      patchedFilledChartInner p R hR htarget hdisjoint
        (data l).χ (μ l) l (ofOriginal q) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  classical
  change oldGlobalInner p R hR htarget hdisjoint hp hpInv g μ r ρ data q = _
  rw [oldGlobalInner, dite_eq_left ⟨l, hactive⟩]
  have hchosen : Classical.choose (⟨l, hactive⟩ : ∃ k, IsActiveEnd p data q k) = l :=
    isActiveEnd_unique p hdisjoint data
      (Classical.choose_spec (⟨l, hactive⟩ : ∃ k, IsActiveEnd p data q k)) hactive
  rw [hchosen]

/-- Away from all active supports, the global tensor is exactly the
transported original metric. -/
theorem globalPatchedInner_ofOriginal_of_no_active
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
    (q : M) (hactive : ¬ ∃ l, IsActiveEnd p data q l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) =
      transportedOriginalInner p R hR htarget hdisjoint hp hpInv g q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  classical
  change oldGlobalInner p R hR htarget hdisjoint hp hpInv g μ r ρ data q = _
  rw [oldGlobalInner, dite_eq_right hactive]

/-- The old-point reading of the global tensor agrees with the local patched
tensor everywhere in an end chart, including outside the cutoff support. -/
theorem globalPatchedInner_ofOriginal_eq_local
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
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J) (q : M) (hq : q ∈ (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) =
      patchedFilledChartInner p R hR htarget hdisjoint
        (data l).χ (μ l) l (ofOriginal q) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  by_cases hs : p l q ∈ tsupport (data l).χ
  · exact globalPatchedInner_ofOriginal_of_active
      p R hR htarget hdisjoint hp hpInv g μ r ρ data l q ⟨hq, hs⟩
  · have hnone : ¬ ∃ k, IsActiveEnd p data q k := by
      rintro ⟨k, hk⟩
      have hkl : k = l := by
        by_contra hkl
        exact Set.disjoint_left.1 (hdisjoint hkl) hk.1 hq
      subst k
      exact hs hk.2
    rw [globalPatchedInner_ofOriginal_of_no_active
      p R hR htarget hdisjoint hp hpInv g μ r ρ data q hnone]
    exact (patchedFilledChartInner_ofOriginal_eq_transported_of_cutoff_eq_zero
      p R hR htarget hdisjoint hp hpInv g μ hconformal
      (data l).χ l q hq (image_eq_zero_of_notMem_tsupport hs)).symm

/-- Every filled end chart reads one and the same global tensor.  This is the
pointwise compatibility needed to transfer local smoothness to the global
section. -/
theorem globalPatchedInner_eq_local_on_filledChart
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
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data x =
      patchedFilledChartInner p R hR htarget hdisjoint
        (data l).χ (μ l) l x := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  cases x with
  | inl q =>
      have hq : q ∈ (p l).source := by
        rw [halfSpaceFilledChart_source, filledChart_source,
          range_filledDiskMap_eq p R hR htarget l] at hx
        simpa [ofOriginal, puncture] using hx
      exact globalPatchedInner_ofOriginal_eq_local
        p R hR htarget hdisjoint hp hpInv g μ hconformal r ρ data l q hq
  | inr k =>
      have hkl : k = l := by
        rw [halfSpaceFilledChart_source, filledChart_source,
          range_filledDiskMap_eq p R hR htarget l] at hx
        simpa [ofOriginal, puncture] using hx
      subst k
      rfl

/-- The global tensor is smooth on every filled end chart because its exact
reading there is the already verified local patched tensor. -/
theorem contMDiffOn_globalPatchedInner_filledChart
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
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod (modelWithCornersSelf ℝ
        (Model2 →L[ℝ] Model2 →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
        (globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data x))
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  apply (contMDiffOn_patchedFilledChartInner
    p R hR htarget hdisjoint hp hpInv (data l).χ (μ l) l
      (data l).contDiffOn_patched).congr
  intro x hx
  rw [globalPatchedInner_eq_local_on_filledChart
    p R hR htarget hdisjoint hp hpInv g μ hconformal r ρ data l x hx]

end SteklovLean.FinitePunctureGlobalMetric

section AxiomCheck

open SteklovLean.FinitePunctureGlobalMetric

/-- info: 'SteklovLean.FinitePunctureGlobalMetric.globalPatchedInner_eq_local_on_filledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globalPatchedInner_eq_local_on_filledChart

/-- info: 'SteklovLean.FinitePunctureGlobalMetric.contMDiffOn_globalPatchedInner_filledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_globalPatchedInner_filledChart

end AxiomCheck
