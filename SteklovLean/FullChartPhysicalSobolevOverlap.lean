module

public import SteklovLean.FullChartBoundaryOverlapWeights
public import SteklovLean.FullChartPhysicalSobolevSpace
public import SteklovLean.FullChartH32PullbackOperator
public import SteklovLean.FiniteCircleSobolevTraceSynthesis

@[expose] public section

/-!
# Bounded fractional matrices between prescribed physical descriptions

Actual compact overlaps lie within both previously chosen safe circle windows.
The true smooth overlap weights therefore give bounded H¹/² and H³/² change
operators at the two original scales, with literal actual-circle readings.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace SteklovLean.FullChartPhysicalSobolevOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryOverlapWeights FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure
open ImmersionCoordinates BoundaryLinePeriodization BoundaryInverseParameter BoundaryRealL2
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r r' : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P}
  {P' : Fin r' → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P'} {scale scale' : ℝ}
  (A : Localization e C F hboundary P Q scale)
  (B : Localization e C F hboundary P' Q' scale') (R : Plateau Q')

include A B in
/-- The original prescribed target margin and source window hold on every compact overlap. -/
theorem overlap_windows (i : Fin r) (j : Fin r') :
    (∀ t ∈ parameters e C (P i) (P' j), |t| < scale * Real.pi / 2) ∧
    transition e (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex)
      (C.centres (P' j).chartIndex) '' parameters e C (P i) (P' j) ⊆
        Ioo (-scale' * Real.pi) (scale' * Real.pi) := by
  constructor
  · rintro t ⟨p, hp, rfl⟩
    exact A.support_margin i _ ⟨p, ⟨hp.1.1, hp.2⟩, rfl⟩
  · rintro _ ⟨t, ⟨p, hp, rfl⟩, rfl⟩
    have hps : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
      simpa only [extChartAt_source] using (P i).core_subset_source hp.1.1
    have he : transition e (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex)
        (C.centres (P' j).chartIndex)
        (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p) =
        boundaryCoordinate e (P' j).modelPoint (C.centres (P' j).chartIndex) p := by
      unfold transition
      rw [physicalPoint_boundaryCoordinate e _ _ (P i).modelPoint_mem_frontier hps hp.2]
    rw [he]
    have hm := abs_lt.mp (B.support_margin j _ ⟨p, ⟨hp.1.2, hp.2⟩, rfl⟩)
    have hpi := mul_pos B.positive_scale Real.pi_pos
    constructor <;> linarith [hm.1, hm.2]

/-- Literal localized pullback of any actual circle field at the original scales. -/
def circlePullback (i : Fin r) (j : Fin r') (g : CircleL2)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  coefficient e C P Q P' Q' R i j (parameter scale θ) *
    (g : AddCircle (2 * Real.pi) → ℝ) (angleParameter scale'
      (transition e (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex)
        (C.centres (P' j).chartIndex) (parameter scale θ)))

include A B in
/-- Geometry constructs both bounded fractional matrices at the prescribed
scales. Their syntheses are genuine pullbacks of the original circle fields. -/
theorem exists_fractional_matrices :
    ∃ (T12 : Fin r → Fin r' → B12 Unit →L[ℝ] B12 Unit)
      (T32 : Fin r → Fin r' → B32 Unit →L[ℝ] B32 Unit),
      (∀ i j f, (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1 / 2) (T12 i j f) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1 / 2) f)) ∧
      ∀ i j f, (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (T32 i j f) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) f) := by
  have hex (i : Fin r) (j : Fin r') :=
    FullChartH32PullbackOperator.exists_bounded_fractional_pullbacks_of_scales e
      (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex) (C.centres (P' j).chartIndex)
      (P i).modelPoint_mem_frontier (P' j).modelPoint_mem_frontier
      (isCompact_parameters e C (P i) (P' j)) (parameters_subset_overlap e C (P i) (P' j))
      B.positive_scale A.positive_scale (overlap_windows A B i j).2 (overlap_windows A B i j).1
  have hzero (i : Fin r) (j : Fin r') (t : ℝ) (ht : t ∉ parameters e C (P i) (P' j)) :
      coefficient e C P Q P' Q' R i j t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun H ↦ ht (support_coefficient e C P Q P' Q' R i j H))
  have hm (i : Fin r) (j : Fin r') : ∃ (T12 : B12 Unit →L[ℝ] B12 Unit)
      (T32 : B32 Unit →L[ℝ] B32 Unit),
      (∀ f, (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1 / 2) (T12 f) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1 / 2) f)) ∧
      ∀ f, (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (T32 f) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) f) := by
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (compact_coefficient e C P Q P' Q' R i j) (smooth_coefficient e C P Q P' Q' R i j) (by simp)
    obtain ⟨T12, _, _, h12⟩ := (hex i j).1 hL (hzero i j)
    obtain ⟨T32, h32⟩ := (hex i j).2 (smooth_coefficient e C P Q P' Q' R i j)
      (support_coefficient e C P Q P' Q' R i j)
    refine ⟨T12, T32, ?_, ?_⟩
    · intro f
      simp only [circleSynthesis_half]
      exact (h12 f).2
    · intro f
      simp only [circleSynthesis_threehalf]
      exact (h32 f).1
  choose T12 T32 h12 h32 using hm
  exact ⟨T12, T32, h12, h32⟩

end SteklovLean.FullChartPhysicalSobolevOverlap

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.overlap_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.overlap_windows

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.circlePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.circlePullback

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_matrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_matrices

end AxiomCheck
