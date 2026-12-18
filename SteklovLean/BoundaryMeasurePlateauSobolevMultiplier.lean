module

public import SteklovLean.FullChartPhysicalSobolevLocalization
public import SteklovLean.FullChartBoundaryPlateau
public import SteklovLean.FullChartPoissonFiniteTrace
public import SteklovLean.PhysicalBanachSpaceChange
public import SteklovLean.FullChartBoundaryH1Pullback

@[expose] public section

/-!
# Fractional Sobolev multipliers for physical boundary plateaus

The plateau attached to a partition piece is one on the support of that
piece and is compactly supported inside the same chart region.  Its actual
line reading therefore acts boundedly on both `H¹` and `H³/²` circle data.
The two actions commute with the coefficient-preserving inclusion.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.BoundaryMeasurePlateauSobolevMultiplier

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryLineLocalization
open FullChartGlobalBoundaryMeasure FullChartBoundaryLengthMeasure
open FullChartPhysicalBoundaryMeasure
open BoundaryMeasureSobolevSpace FullChartBoundarySobolevMultiplier
open FullChartPoissonFiniteTrace
open ImmersionCoordinates BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryRealL2 BoundaryInverseParameter BoundaryLinePeriodization
open FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale) (R : Plateau Q)

include A R in
/-- Every physical plateau gives compatible bounded multipliers on the
actual circle `H¹` and `H³/²` carriers. -/
theorem exists_multipliers :
    ∃ (T1 : Fin r → V1 Unit →L[ℝ] V1 Unit)
      (T32 : Fin r → B32 Unit →L[ℝ] B32 Unit),
      (∀ i f, (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (T1 i f) :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
          (parameter scale θ) *
            (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f :
              AddCircle (2 * Real.pi) → ℝ) θ) ∧
      (∀ i f, (i12 (j32 (T32 i f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
          (parameter scale θ) *
            (i12 (j32 f) () : AddCircle (2 * Real.pi) → ℝ) θ) ∧
      (∀ i f, T1 i (i32 f) = i32 (T32 i f)) ∧
      ∀ i (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)),
        T1 i (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i) =
          A.localData (by norm_num : (0 : ℝ) ≤ 1) u i := by
  have hcore (i : Fin r) :
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
          coreBoundary e C (P i) ⊆
        parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex) := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e _ _ (P i).modelPoint_mem_frontier
      (by simpa only [extChartAt_source] using (P i).core_subset_source hp.1) hp.2
  have hsmooth (i : Fin r) : ContDiff ℝ ∞
      (lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)) :=
    contDiff_lineWeight e _ _ _ (P i).modelPoint_mem_frontier (R.compact_support i)
      (by intro p hp
          simpa only [extChartAt_source] using
            (P i).core_subset_source ((P i).region_subset_core (R.support_region i hp)))
      (R.cutoff i).contMDiff
  have hsupp (i : Fin r) : tsupport
      (lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)) ⊆
        boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
          coreBoundary e C (P i) := by
    apply (tsupport_lineWeight_subset e _ _ _ (P i).modelPoint_mem_frontier
      (R.compact_support i)
      (by intro p hp
          simpa only [extChartAt_source] using
            (P i).core_subset_source ((P i).region_subset_core (R.support_region i hp)))).trans
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨(P i).region_subset_core (R.support_region i hp.1), hp.2⟩, rfl⟩
  have hex32 (i : Fin r) := FullChartBoundarySobolevMultiplier.exists_multipliers
    e (P i).modelPoint (C.centres (P i).chartIndex) (hcore i)
      (P i).modelPoint_mem_frontier
      (isCompact_coordinate_image e _ _ (isCompact_coreBoundary e C (P i))
        (coreBoundary_subset_source e C (P i)))
      A.positive_scale (A.support_margin i) (hsmooth i) (hsupp i)
  choose T12 T32 h12 h32 hcomm12 using hex32
  have hzero (i : Fin r) (t : ℝ)
      (ht : t ∉ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
        coreBoundary e C (P i)) :
      lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i) t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hsupp i H))
  have hrange (i : Fin r) :
      range ((plateauCircleMultiplier e C P Q R scale i).comp
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1))) ⊆
      range (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)) := by
    rintro _ ⟨f, rfl⟩
    let K := boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i)
    have hKU : K ⊆ overlap e (P i).modelPoint (C.centres (P i).chartIndex)
        (C.centres (P i).chartIndex) := fun t ht ↦
      ⟨hcore i ht, physicalPoint_mem_source e _ _ (hcore i ht)⟩
    have hwindow : transition e (P i).modelPoint (P i).modelPoint
        (C.centres (P i).chartIndex) (C.centres (P i).chartIndex) '' K ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi) := by
      rintro _ ⟨t, ht, rfl⟩
      have he : transition e (P i).modelPoint (P i).modelPoint
          (C.centres (P i).chartIndex) (C.centres (P i).chartIndex) t = t :=
        boundaryCoordinate_physicalPoint e _ _ (hcore i ht)
      rw [he]
      have hm := abs_lt.mp (A.support_margin i t ht)
      have hp := mul_pos A.positive_scale Real.pi_pos
      constructor <;> linarith [hm.1, hm.2]
    have hKI : K ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
      intro t ht
      have hm := abs_lt.mp (A.support_margin i t ht)
      have hp := mul_pos A.positive_scale Real.pi_pos
      constructor <;> linarith [hm.1, hm.2]
    obtain ⟨g, hg, _⟩ := FullChartBoundaryH1Pullback.exists_pullback e
      (P i).modelPoint (P i).modelPoint (C.centres (P i).chartIndex)
      (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier
      (P i).modelPoint_mem_frontier
      (isCompact_coordinate_image e _ _ (isCompact_coreBoundary e C (P i))
        (coreBoundary_subset_source e C (P i))) hKU A.positive_scale A.positive_scale
      hwindow hKI (hsmooth i) (hsupp i) f
    refine ⟨g, ?_⟩
    change circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) g =
      plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f)
    apply Lp.ext
    filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f), hg] with θ hpull hgθ
    rw [hpull, hgθ]
    by_cases ht : parameter scale θ ∈ K
    · have he : transition e (P i).modelPoint (P i).modelPoint
          (C.centres (P i).chartIndex) (C.centres (P i).chartIndex)
            (parameter scale θ) = parameter scale θ :=
        boundaryCoordinate_physicalPoint e _ _ (hcore i ht)
      rw [he, angleParameter_parameter A.positive_scale]
      rfl
    · rw [hzero i _ ht, zero_mul]
      change 0 = lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
        (R.cutoff i) (parameter scale θ) * _
      rw [hzero i _ ht, zero_mul]
  choose T1 hT1 using fun i ↦ PhysicalBanachSpaceChange.exists_lift_of_range_subset
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1))
    ((plateauCircleMultiplier e C P Q R scale i).comp
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)))
    (circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1)) (hrange i)
  have hread1 (i : Fin r) (f : V1 Unit) :
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (T1 i f) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
        (parameter scale θ) *
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f :
            AddCircle (2 * Real.pi) → ℝ) θ := by
    rw [hT1 i f]
    exact plateauCircleMultiplier_coe_ae e C P Q R scale i _
  refine ⟨T1, T32, hread1, h32, ?_, ?_⟩
  · intro i f
    apply circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1)
    rw [hT1 i (i32 f)]
    simp only [ContinuousLinearMap.comp_apply]
    have hi32 (g : B32 Unit) : i32 g =
        conjugateSymmetricFiniteHsInclusion (by norm_num : (1 : ℝ) ≤ 3 / 2) g := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [] with p
      rw [i32_apply_coeff, conjugateSymmetricFiniteHsInclusion_apply_coeff]
    have hf := circleSynthesis_inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) f
    have hout := circleSynthesis_inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) (T32 i f)
    change plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (i32 f)) =
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (i32 (T32 i f))
    rw [hi32 f, hi32 (T32 i f)]
    rw [hf, hout, circleSynthesis_threehalf, circleSynthesis_threehalf]
    apply Lp.ext
    exact (plateauCircleMultiplier_coe_ae e C P Q R scale i _).trans (h32 i f).symm
  · intro i u
    apply circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1)
    rw [hT1 i (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i)]
    simp only [ContinuousLinearMap.comp_apply]
    have hlocal := congrArg (fun d : Fin r → CircleL2 ↦ d i)
      (A.synthesis_localData (by norm_num : (0 : ℝ) ≤ 1) u)
    change circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)
      (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i) =
        A.localize (A.physical (by norm_num : (0 : ℝ) ≤ 1) u) i at hlocal
    rw [hlocal]
    apply Lp.ext
    let q : M → ℝ := A.physical (by norm_num : (0 : ℝ) ≤ 1) u
    have hread := A.reading i (A.physical (by norm_num : (0 : ℝ) ≤ 1) u) q .rfl
    filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i
      (A.localize (A.physical (by norm_num : (0 : ℝ) ≤ 1) u) i), hread] with θ hp hr
    rw [hp, hr]
    change lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
        (parameter scale θ) *
          (FullChartBoundaryLocalizationSystem.weight e C P Q i (parameter scale θ) * _) = _
    rw [← mul_assoc, FullChartPoissonFiniteTrace.lineWeight_plateau_mul_weight e C P Q R i]

end SteklovLean.BoundaryMeasurePlateauSobolevMultiplier

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasurePlateauSobolevMultiplier.exists_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePlateauSobolevMultiplier.exists_multipliers

end AxiomCheck
