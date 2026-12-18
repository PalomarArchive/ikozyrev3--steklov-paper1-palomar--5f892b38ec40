module
public import SteklovLean.BoundaryMeasurePhysicalH1
public import SteklovLean.BoundaryWeakPeriodization
public import SteklovLean.CompactWeakLineGluing
public import SteklovLean.WeakLineUnweight
public import SteklovLean.BoundaryPhysicalLocalWeakReadings
public import SteklovLean.BoundaryPhysicalWeakReadings

@[expose] public section

/-! Reconstruction of physical H¹ from literal local weak readings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ENNReal ContDiff Topology BigOperators

namespace SteklovLean.BoundaryMeasureSobolevSpace.Localization
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryLocalizationSystem
open BoundaryLinePeriodization BoundaryRealL2
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M} {r : ℕ}
  {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale)

theorem local_weak_readings_of_mem_range (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (q : M → ℝ) (hq : (A.physical (by norm_num) u : M → ℝ) =ᵐ[ν] q)
    (z : E) (c : M) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : ℝ} (hx : x ∈ parameterDomain e z c) :
    ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ ∃ g : ℝ → ℝ,
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (fun y ↦ q (physicalPoint e z c y)) g 1 W := by
  classical
  let p := physicalPoint e z c x
  have hb := physicalPoint_isBoundaryPoint e z c hz hx
  have hone := Q.sum_eq_one hb
  have hex : ∃ i, Q.weights i p ≠ 0 := by
    by_contra hn
    have hall : ∀ i, Q.weights i p = 0 := by simpa using hn
    have hsum : (∑ i, Q.weights i p) = 0 := Finset.sum_eq_zero (fun i _ ↦ hall i)
    change (∑ i, Q.weights i p) = 1 at hone
    exact zero_ne_one (hsum.symm.trans hone)
  obtain ⟨i,hi⟩ := hex
  have hp : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
    have hc := (P i).core_subset_source (Q.support_subset_core i (subset_tsupport _ hi))
    simpa only [extChartAt_source] using hc
  let y := boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p
  have hy : weight e C P Q i y ≠ 0 := by
    change weight e C P Q i (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p) ≠ 0
    have H := physical_reading_weight e C P Q i hb
    change (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source.indicator
      (weight e C P Q i ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) p = Q.weights i p at H
    rw [indicator_of_mem hp] at H
    have H' : weight e C P Q i y = Q.weights i p := H
    exact H'.trans_ne hi
  obtain ⟨V,hV,hyV,g,hg⟩ := A.exists_local_weak_reading u q hq i hy
  let B := transitionHomeomorph e z (P i).modelPoint c (C.centres (P i).chartIndex)
    hz (P i).modelPoint_mem_frontier
  have hxB : x ∈ B.source := ⟨hx,hp⟩
  have hxV : B x ∈ V := hyV
  have H := WeakLineCompactChain.weakLine_comp_locallyL2 B
    (fun s hs ↦ contDiffAt_transition e z (P i).modelPoint c (C.centres (P i).chartIndex) hz hs)
    (fun s hs ↦ contDiffAt_transition e (P i).modelPoint z (C.centres (P i).chartIndex) c
      (P i).modelPoint_mem_frontier hs) hg
  refine ⟨B.source ∩ B ⁻¹' V,B.isOpen_inter_preimage hV,⟨hxB,hxV⟩,_,
    H.congr_on ?_ (fun _ _ ↦ rfl)⟩
  intro s hs
  exact congrArg q (physicalPoint_transition e z (P i).modelPoint c (C.centres (P i).chartIndex)
    hz (P i).modelPoint_mem_frontier hs.1)
theorem mem_range_one_iff_local_weak_readings (u : Lp ℝ 2 ν) (q : M → ℝ)
    (hq : (u : M → ℝ) =ᵐ[ν] q) :
    u ∈ range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) ↔
      ∀ (z : E) (c : M), z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
        ∀ x ∈ parameterDomain e z c, ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧
          ∃ g : ℝ → ℝ, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (fun y ↦ q (physicalPoint e z c y)) g 1 W := by
  constructor
  · rintro ⟨v,rfl⟩
    exact A.local_weak_readings_of_mem_range v q hq
  · intro H
    apply A.mem_range_one_of_local_weak_readings u q hq
    intro i x hx
    apply H (P i).modelPoint (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier x
    obtain ⟨p,hp,rfl⟩ := support_weight e C P Q i hx
    apply boundaryCoordinate_mem_domain e (P i).modelPoint (C.centres (P i).chartIndex)
      (P i).modelPoint_mem_frontier ?_ hp.2
    simpa only [extChartAt_source] using (P i).core_subset_source hp.1
end SteklovLean.BoundaryMeasureSobolevSpace.Localization
