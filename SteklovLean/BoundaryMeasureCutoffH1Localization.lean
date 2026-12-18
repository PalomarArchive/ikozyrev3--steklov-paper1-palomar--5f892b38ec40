module

public import SteklovLean.FullChartBoundaryCutoffOverlapWeights
public import SteklovLean.BoundaryMeasureSobolevSpace
public import SteklovLean.FullChartBoundaryH1Pullback
public import SteklovLean.FullChartH12PullbackBounds
public import SteklovLean.PhysicalBanachSpaceChange

@[expose] public section

/-!
# Circle H¹ localization by an arbitrary compact boundary cutoff

A physical boundary `H¹` field is represented in a finite source
localization.  A smooth compact cutoff in one possibly different target chart
is split by source plateaux, pulled through every actual chart overlap, and
summed.  The result is a genuine circle `H¹` field with the literal cutoff
physical reading.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.BoundaryMeasureCutoffH1Localization

theorem one_nonneg : (0 : ℝ) ≤ 1 := by norm_num

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryCutoffOverlapWeights FullChartBoundaryLocalizationSystem
open FullChartBoundaryLineLocalization FullChartH12PullbackBounds
open BoundaryMeasureSobolevSpace BoundaryLinePeriodization BoundaryInverseParameter
open BoundaryRealL2 BoundaryCircle FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M} {r : ℕ}
  {P' : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P'}
  {sourceScale targetScale : ℝ}
  (A : Localization e C ν P' Q' sourceScale) (R : Plateau Q')
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (ψ : ℝ → ℝ)

/-- Literal pullback of one source circle field, multiplied by the arbitrary
target cutoff and its source plateau. -/
def circlePullback (j : Fin r) (g : CircleL2)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  coefficient e C P P' R ψ j (parameter targetScale θ) *
    (g : AddCircle (2 * Real.pi) → ℝ) (angleParameter sourceScale
      (transition e P.modelPoint (P' j).modelPoint
        (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
          (parameter targetScale θ)))

include A in
/-- The source localization window contains every transitioned compact
overlap. -/
theorem source_overlap_window (j : Fin r) :
    transition e P.modelPoint (P' j).modelPoint
      (C.centres P.chartIndex) (C.centres (P' j).chartIndex) ''
        parameters e C P (P' j) ⊆
      Ioo (-sourceScale * Real.pi) (sourceScale * Real.pi) := by
  rintro _ ⟨t, ⟨p, hp, rfl⟩, rfl⟩
  have hps : p ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using P.core_subset_source hp.1.1
  have he : transition e P.modelPoint (P' j).modelPoint
      (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
        (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
      boundaryCoordinate e (P' j).modelPoint
        (C.centres (P' j).chartIndex) p := by
    unfold transition
    rw [physicalPoint_boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier hps hp.2]
  rw [he]
  have hm := abs_lt.mp (A.support_margin j _ ⟨p, ⟨hp.1.2, hp.2⟩, rfl⟩)
  have hpi := mul_pos A.positive_scale Real.pi_pos
  constructor <;> linarith [hm.1, hm.2]

include P in
/-- A prescribed target margin contains every compact overlap in the target
circle window. -/
theorem target_overlap_window (htarget : 0 < targetScale)
    (hmargin : ∀ t ∈ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P,
        |t| < targetScale * Real.pi / 2) (j : Fin r) :
    parameters e C P (P' j) ⊆
      Ioc (-targetScale * Real.pi) (targetScale * Real.pi) := by
  intro t ht
  have hm : |t| < targetScale * Real.pi / 2 := by
    apply hmargin t
    obtain ⟨p, hp, rfl⟩ := ht
    exact ⟨p, ⟨hp.1.1, hp.2⟩, rfl⟩
  have hpi := mul_pos htarget Real.pi_pos
  have hab := abs_lt.mp hm
  constructor <;> linarith [hab.1, hab.2]

include A P R ψ in
/-- One source H¹ slot has a genuine target H¹ pullback. -/
theorem exists_one_overlap (htarget : 0 < targetScale)
    (hmargin : ∀ t ∈ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P,
        |t| < targetScale * Real.pi / 2)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P)
    (j : Fin r) (f : ConjugateSymmetricFiniteHs Unit 1) :
    ∃ g : ConjugateSymmetricFiniteHs Unit 1,
      (circleSynthesis one_nonneg g :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (sourceScale := sourceScale) (targetScale := targetScale)
          R P ψ j (circleSynthesis one_nonneg f) := by
  obtain ⟨g, hg, _⟩ := FullChartBoundaryH1Pullback.exists_pullback e
    P.modelPoint (P' j).modelPoint (C.centres P.chartIndex)
      (C.centres (P' j).chartIndex) P.modelPoint_mem_frontier
      (P' j).modelPoint_mem_frontier
      (isCompact_parameters e C P (P' j)) (parameters_subset_overlap e C P (P' j))
      A.positive_scale htarget (source_overlap_window A P j)
      (target_overlap_window (targetScale := targetScale) P htarget hmargin j)
      (smooth_coefficient e C P P' R ψ hψ hψK j)
      (support_coefficient e C P P' R ψ hψK j) f
  exact ⟨g, hg⟩

include A P R ψ in
/-- Pulling one actual source localization through the overlap gives its
literal physical partition summand multiplied by the target cutoff. -/
theorem circlePullback_localize
    (htarget : 0 < targetScale)
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P)
    (v : Lp ℝ 2 ν) (j : Fin r) :
    circlePullback (sourceScale := sourceScale) (targetScale := targetScale)
      R P ψ j (A.localize v j) =ᵐ[CircleMeasure]
      fun θ ↦ ψ (parameter targetScale θ) *
        Q'.weights j (physicalPoint e P.modelPoint (C.centres P.chartIndex)
          (parameter targetScale θ)) *
        (v : M → ℝ) (physicalPoint e P.modelPoint (C.centres P.chartIndex)
          (parameter targetScale θ)) := by
  have hzero (t : ℝ) (ht : t ∉ parameters e C P (P' j)) :
      coefficient e C P P' R ψ j t = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun H ↦ ht (support_coefficient e C P P' R ψ hψK j H))
  have hU := parameters_subset_overlap e C P (P' j)
  have hw := source_overlap_window A P j
  have hread := localized_pullback_ae_congr e P.modelPoint (P' j).modelPoint
    (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
    P.modelPoint_mem_frontier (P' j).modelPoint_mem_frontier
    (isCompact_parameters e C P (P' j)) hU A.positive_scale htarget
    (hw.trans Ioo_subset_Icc_self) hzero (A.reading j v (v : M → ℝ) .rfl)
  apply hread.trans
  filter_upwards [] with θ
  by_cases ht : parameter targetScale θ ∈ parameters e C P (P' j)
  · have hθ := parameter_angleParameter A.positive_scale
      (Ioo_subset_Ioc_self (hw (mem_image_of_mem _ ht)))
    have hphys := physicalPoint_transition e P.modelPoint (P' j).modelPoint
      (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
      P.modelPoint_mem_frontier (P' j).modelPoint_mem_frontier (hU ht)
    have hweight : weight e C P' Q' j
        (transition e P.modelPoint (P' j).modelPoint
          (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
            (parameter targetScale θ)) =
        Q'.weights j (physicalPoint e P.modelPoint (C.centres P.chartIndex)
          (parameter targetScale θ)) := by
      change lineWeight e _ _ _ _ = _
      rw [lineWeight_apply e _ _ _
        (transition_mem_overlap e P.modelPoint (P' j).modelPoint
          (C.centres P.chartIndex) (C.centres (P' j).chartIndex)
          P.modelPoint_mem_frontier (P' j).modelPoint_mem_frontier (hU ht)).1,
        hphys]
    rw [hθ, hweight, hphys, ← mul_assoc,
      coefficient_mul_source_weight e C P P' R ψ hψK]
  · have hz := hzero _ ht
    have hr := coefficient_mul_source_weight e C P P' R ψ hψK j
      (parameter targetScale θ)
    rw [hz, zero_mul] at hr
    rw [hz, zero_mul, ← hr, zero_mul]

include A P R ψ in
/-- Summing all source overlap pullbacks produces a true circle H¹ field
whose value is the arbitrary cutoff times the physical H¹ field. -/
theorem exists_cutoff_h1 (htarget : 0 < targetScale)
    (hmargin : ∀ t ∈ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P,
        |t| < targetScale * Real.pi / 2)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P)
    (u : A.Space one_nonneg) :
    ∃ g : ConjugateSymmetricFiniteHs Unit 1,
      (circleSynthesis one_nonneg g :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ ψ (parameter targetScale θ) *
          (A.physical one_nonneg u : M → ℝ)
            (physicalPoint e P.modelPoint (C.centres P.chartIndex)
              (parameter targetScale θ)) := by
  choose g hg using fun j ↦ exists_one_overlap
    (targetScale := targetScale) A R P ψ htarget hmargin hψ hψc hψK j
      (A.localData one_nonneg u j)
  refine ⟨∑ j, g j, ?_⟩
  rw [map_sum]
  have hj (j : Fin r) :
      (circleSynthesis one_nonneg (g j) :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (sourceScale := sourceScale) (targetScale := targetScale)
          R P ψ j (A.localize (A.physical one_nonneg u) j) := by
    have he := congrArg (fun d : Fin r → CircleL2 ↦ d j)
      (A.synthesis_localData one_nonneg u)
    change circleSynthesis one_nonneg
      (A.localData one_nonneg u j) =
        A.localize (A.physical one_nonneg u) j at he
    rw [← he]
    exact hg j
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j ↦ circleSynthesis one_nonneg (g j)),
    ae_all_iff.mpr hj,
    ae_all_iff.mpr (fun j ↦ circlePullback_localize
      (targetScale := targetScale) A R P ψ htarget hψK
        (A.physical one_nonneg u) j)] with θ hsum hpull hread
  rw [Finset.sum_apply] at hsum
  rw [hsum, Finset.sum_congr rfl (fun j _ ↦ (hpull j).trans (hread j))]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  by_cases ht : parameter targetScale θ ∈
      parameterDomain e P.modelPoint (C.centres P.chartIndex)
  · rw [Q'.sum_eq_one (physicalPoint_isBoundaryPoint e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier ht), mul_one]
  · have hψD := support_cutoff_subset_domain e C P ψ hψK
    have hz : ψ (parameter targetScale θ) = 0 := notMem_support.mp
      (fun h ↦ ht (hψD (subset_tsupport ψ h)))
    simp only [hz, zero_mul]

include A P R ψ in
/-- If a bounded L² localizer has the literal cutoff reading, the geometric
range theorem and the closed graph theorem lift it to a bounded circle H¹
operator. -/
theorem exists_cutoff_h1_operator (htarget : 0 < targetScale)
    (hmargin : ∀ t ∈ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P,
        |t| < targetScale * Real.pi / 2)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C P)
    (L : Lp ℝ 2 ν →L[ℝ] CircleL2)
    (hL : ∀ v,
      (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ ψ (parameter targetScale θ) *
          (v : M → ℝ) (physicalPoint e P.modelPoint (C.centres P.chartIndex)
            (parameter targetScale θ))) :
    ∃ T : A.Space one_nonneg →L[ℝ]
        ConjugateSymmetricFiniteHs Unit 1,
      ∀ u, circleSynthesis one_nonneg (T u) =
        L (A.physical one_nonneg u) := by
  let hnorm : NormedSpace ℝ (A.Space one_nonneg) := inferInstance
  let hcomplete : CompleteSpace (A.Space one_nonneg) :=
    A.completeSpace_space one_nonneg
  have hrange : range
      (L.comp (A.physical one_nonneg)) ⊆
      range (circleSynthesis one_nonneg) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨g, hg⟩ := exists_cutoff_h1
      (targetScale := targetScale) A R P ψ htarget hmargin hψ hψc hψK u
    refine ⟨g, ?_⟩
    apply Lp.ext
    exact hg.trans (hL (A.physical one_nonneg u)).symm
  exact @PhysicalBanachSpaceChange.exists_lift_of_range_subset
    (ConjugateSymmetricFiniteHs Unit 1) (A.Space one_nonneg) CircleL2
    inferInstance inferInstance inferInstance inferInstance hnorm hcomplete
    inferInstance inferInstance
    (circleSynthesis one_nonneg)
    (L.comp (A.physical one_nonneg))
    (circleSynthesis_injective one_nonneg) hrange

end SteklovLean.BoundaryMeasureCutoffH1Localization

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasureCutoffH1Localization.exists_cutoff_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureCutoffH1Localization.exists_cutoff_h1

/-- info: 'SteklovLean.BoundaryMeasureCutoffH1Localization.exists_cutoff_h1_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureCutoffH1Localization.exists_cutoff_h1_operator

end AxiomCheck
