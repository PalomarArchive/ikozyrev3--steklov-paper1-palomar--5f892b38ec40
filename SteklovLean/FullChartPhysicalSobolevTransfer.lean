module

public import SteklovLean.FullChartPhysicalSobolevTransferReading
public import SteklovLean.FullChartPhysicalSobolevScale

@[expose] public section

/-!
# Bounded transfers between the complete physical Sobolev descriptions

The constructed overlap matrices act on the original local data. Their
finite synthesis equals the target localization of the unchanged physical
field. The exact compatibility graph therefore gives a bounded transfer.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure ImmersionCoordinates
open BoundaryRealL2 BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale FiniteCircleSobolevSynthesis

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


/-- Any proved fractional matrix lifts to a bounded map on the actual full
physical spaces. Its compatibility is derived from original physical readings. -/
theorem exists_transfer {s : ℝ} (hs : 0 ≤ s)
    (T : Fin r → Fin r' → ConjugateSymmetricFiniteHs Unit s →L[ℝ] ConjugateSymmetricFiniteHs Unit s)
    (hT : ∀ i j f, (circleSynthesis hs (T i j f) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale') R i j (circleSynthesis hs f)) :
    ∃ U : B.Space hs →L[ℝ] A.Space hs, ∀ u, A.physical hs (U u) = B.physical hs u := by
  let D : B.Space hs →L[ℝ] Data r s :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit s)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i ↦ ∑ j, (T i j).comp
        ((PiLp.proj 2 (fun _ : Fin r' ↦ ConjugateSymmetricFiniteHs Unit s) j).comp (B.localData hs))))
  have hD (u : B.Space hs) : synthesis hs r (D u) = A.localize (B.physical hs u) := by
    funext i
    change circleSynthesis hs ((∑ j, (T i j).comp
      ((PiLp.proj 2 (fun _ : Fin r' ↦ ConjugateSymmetricFiniteHs Unit s) j).comp (B.localData hs))) u) = _
    rw [sum_apply, map_sum]
    have hj (j : Fin r') :
        (circleSynthesis hs (T i j (B.localData hs u j)) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale')
            R i j (B.localize (B.physical hs u) j) := by
      have h := hT i j (B.localData hs u j)
      have he := congrArg (fun f : Fin r' → CircleL2 ↦ f j) (B.synthesis_localData hs u)
      change circleSynthesis hs (B.localData hs u j) = B.localize (B.physical hs u) j at he
      rw [he] at h
      exact h
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ circleSynthesis hs (T i j (B.localData hs u j))),
      ae_all_iff.mpr hj, sum_circlePullback_localize A B R (B.physical hs u) i] with θ hsum hθ htarget
    rw [Finset.sum_apply] at hsum
    exact hsum.trans ((Finset.sum_congr rfl (fun j _ ↦ hθ j)).trans htarget)
  exact ⟨A.lift hs (B.physical hs) D hD, fun u ↦ A.physical_lift hs (B.physical hs) D hD u⟩

omit R in
set_option maxHeartbeats 800000 in
/-- The original compact geometry supplies both full bounded fractional
transfers. No local matrix or output compatibility is an input. -/
theorem exists_fractional_transfers [SecondCountableTopology M] :
    ∃ (U12 : B.Space (by norm_num : (0 : ℝ) ≤ 1 / 2) →L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (U32 : B.Space (by norm_num : (0 : ℝ) ≤ 3 / 2) →L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2) (U12 u) = B.physical (by norm_num) u) ∧
      ∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) (U32 u) = B.physical (by norm_num) u := by
  obtain ⟨R⟩ := exists_plateau Q'
  obtain ⟨T12, T32, h12, h32⟩ := exists_fractional_matrices A B R
  obtain ⟨U12, hu12⟩ := exists_transfer A B R (by norm_num : (0 : ℝ) ≤ 1 / 2) T12 h12
  obtain ⟨U32, hu32⟩ := exists_transfer A B R (by norm_num : (0 : ℝ) ≤ 3 / 2) T32 h32
  exact ⟨U12, U32, hu12, hu32⟩

end SteklovLean.FullChartPhysicalSobolevOverlap

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_transfer

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_transfers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_transfers

end AxiomCheck
