module

public import SteklovLean.FullChartBoundaryLocalizationSystem
public import SteklovLean.FullChartBoundaryL2Localization
public import SteklovLean.FullChartBoundaryCircleToPiece
public import SteklovLean.BoundaryPatchCommonWindow

@[expose] public section

/-!
# Exact reconstruction from genuine finite physical boundary localizations

On a prescribed smooth physical partition and a common window containing its
compact parameter cores, bounded circle localization has a bounded physical
reconstruction. Each returned localization is the original physical weight
times the original field, and the sum recovers that field in physical L².
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryL2Reconstruction

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem FullChartBoundaryL2Localization
open FullChartBoundaryCircleToPiece ImmersionCoordinates BoundaryLinePeriodization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  {scale : ℝ} (hs : 0 < scale)
  (hwindow : ∀ i, boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
    coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi))

local notation "ν" => boundaryMeasure e C F hboundary
local notation "X" => BoundaryL2 e C F hboundary
local notation "Y" => BoundaryRealL2.CircleL2

include hs hwindow in
set_option maxHeartbeats 1600000 in
private theorem exists_piece_operators (i : Fin r) :
    ∃ (L : X →L[ℝ] Y) (R : Y →L[ℝ] X),
      (∀ (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ weight e C P Q i (parameter scale θ) *
            q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ))) ∧
      ∀ (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (R (L v) : M → ℝ) =ᵐ[ν] fun p ↦ Q.weights i p * q p := by
  let S := coreBoundary e C (P i)
  have hS := isCompact_coreBoundary e C (P i)
  have hSc := coreBoundary_subset_source e C (P i)
  have hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := fun _ hp ↦ hp.2
  obtain ⟨L, B, hB, hbound, hL⟩ := exists_circleLocalization e C F hboundary
    (P i).modelPoint (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier hS hSc hSb
    (weight e C P Q i) (smooth_weight e C P Q i).continuous (support_weight e C P Q i) hs
  obtain ⟨R, A, hA, hRbound, hR⟩ := exists_circleToPiece e C F hboundary
    (P i).modelPoint (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier hS hSc hSb hs (hwindow i)
  let Z := FiniteL2Gluing.extend ν hS.measurableSet (Subset.refl S)
  refine ⟨L, Z.comp R, hL, ?_⟩
  intro v q hv
  have hlocal := hR (L v)
    (fun t ↦ weight e C P Q i t * q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t))
    (hL v q hv)
  have hboundary_ae : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C F hboundary).2.1]
    exact ae_restrict_mem
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet
  filter_upwards [FiniteL2Gluing.extend_coe_ae ν hS.measurableSet (Subset.refl S) (R (L v)),
    ae_imp_of_ae_restrict hlocal, hboundary_ae] with p hp hread hpb
  change (Z (R (L v)) : M → ℝ) p = _
  rw [hp]
  by_cases hpS : p ∈ S
  · rw [indicator_of_mem hpS, hread hpS]
    simp only [comp_apply, physicalPoint_boundaryCoordinate e _ _ (P i).modelPoint_mem_frontier
      (hSc hpS) (hSb hpS)]
    have hw := physical_reading_weight e C P Q i hpb
    rw [indicator_of_mem (hSc hpS), comp_apply] at hw
    rw [hw]
  · rw [indicator_of_notMem hpS]
    have hw : Q.weights i p = 0 := notMem_support.mp (fun h ↦
      hpS ⟨Q.support_subset_core i (subset_tsupport (Q.weights i) h), hpb⟩)
    simp only [hw, zero_mul]

include hs hwindow in
set_option maxHeartbeats 1600000 in
/-- Genuine local circle readings admit bounded physical return maps; their
finite sum is the identity, with exact product readings on arbitrary representatives. -/
theorem exists_reconstructing_family :
    ∃ (L : Fin r → X →L[ℝ] Y) (R : Fin r → Y →L[ℝ] X),
      (∑ i, (R i).comp (L i)) = ContinuousLinearMap.id ℝ X ∧
      (∀ i (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (L i v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ weight e C P Q i (parameter scale θ) *
            q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ))) ∧
      ∀ i (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (R i (L i v) : M → ℝ) =ᵐ[ν] fun p ↦ Q.weights i p * q p := by
  classical
  choose L R hL hR using exists_piece_operators e C F hboundary P Q hs hwindow
  refine ⟨L, R, ?_, hL, hR⟩
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have hreads : ∀ᵐ p ∂ν, ∀ i, (R i (L i v) : M → ℝ) p = Q.weights i p * (v : M → ℝ) p :=
    ae_all_iff.mpr (fun i ↦ hR i v (v : M → ℝ) Filter.EventuallyEq.rfl)
  have hboundary_ae : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C F hboundary).2.1]
    exact ae_restrict_mem
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ R i (L i v)), hreads, hboundary_ae]
    with p hp hread hpb
  rw [hp]
  simp only [Finset.sum_apply, hread, ← Finset.sum_mul, Q.sum_eq_one hpb, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Compactness constructs a common genuine parameter window above any
prescribed lower bound, for the already selected finite physical patches. -/
theorem exists_common_window (lower : ℝ) :
    ∃ scale : ℝ, 0 < scale ∧ lower < scale ∧ ∀ i,
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
        coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
  exact BoundaryPatchCommonWindow.exists_common_window e C P lower

set_option maxHeartbeats 1600000 in
/-- A geometric common scale gives a bounded injective localization into
actual circle L² classes and a bounded left inverse on physical boundary L².
The local representatives are the original physical partition products. -/
theorem exists_splitLocalization (lower : ℝ) :
    ∃ (scale : ℝ) (_hs : 0 < scale)
      (L : X →L[ℝ] (Fin r → Y)) (R : (Fin r → Y) →L[ℝ] X),
      lower < scale ∧ R.comp L = ContinuousLinearMap.id ℝ X ∧ Function.Injective L ∧
      ∀ i (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (L v i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ weight e C P Q i (parameter scale θ) *
            q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) := by
  classical
  obtain ⟨scale, hs, hlower, hw⟩ := exists_common_window e C P lower
  obtain ⟨L, R, hsum, hL, hR⟩ := exists_reconstructing_family e C F hboundary P Q hs hw
  let A : X →L[ℝ] (Fin r → Y) := ContinuousLinearMap.pi L
  let B : (Fin r → Y) →L[ℝ] X := ∑ i, (R i).comp (ContinuousLinearMap.proj i)
  have hid : B.comp A = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    intro v
    change (∑ i, (R i).comp (ContinuousLinearMap.proj i)) (A v) = v
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.pi_apply, A, ContinuousLinearMap.id_apply] using
        congrArg (fun T : X →L[ℝ] X ↦ T v) hsum
  have hleft : Function.LeftInverse B A := fun v ↦
    congrArg (fun T : X →L[ℝ] X ↦ T v) hid
  exact ⟨scale, hs, A, B, hlower, hid, hleft.injective, hL⟩

set_option maxHeartbeats 1600000 in
/-- The original compact-boundary geometry constructs the cover, smooth
partition, common scale, actual bounded localization and its bounded left
inverse. None of those objects is assumed as analytical input. -/
theorem exists_finite_splitLocalization [SecondCountableTopology M] (lower : ℝ) :
    ∃ (r : ℕ) (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
      (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P),
      (∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region) ∧
      ∃ (scale : ℝ) (_hs : 0 < scale)
        (L : X →L[ℝ] (Fin r → Y)) (R : (Fin r → Y) →L[ℝ] X),
        lower < scale ∧ R.comp L = ContinuousLinearMap.id ℝ X ∧ Function.Injective L ∧
        ∀ i (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
          (L v i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
            fun θ ↦ weight e C P Q i (parameter scale θ) *
              q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) := by
  obtain ⟨r, P, hcover, ⟨Q⟩⟩ := exists_finite_partition ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  exact ⟨r, P, Q, hcover, exists_splitLocalization e C F hboundary P Q lower⟩

end SteklovLean.FullChartBoundaryL2Reconstruction

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryL2Reconstruction.exists_reconstructing_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryL2Reconstruction.exists_reconstructing_family

/-- info: 'SteklovLean.FullChartBoundaryL2Reconstruction.exists_common_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryL2Reconstruction.exists_common_window

/-- info: 'SteklovLean.FullChartBoundaryL2Reconstruction.exists_splitLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryL2Reconstruction.exists_splitLocalization

/-- info: 'SteklovLean.FullChartBoundaryL2Reconstruction.exists_finite_splitLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryL2Reconstruction.exists_finite_splitLocalization

end AxiomCheck
