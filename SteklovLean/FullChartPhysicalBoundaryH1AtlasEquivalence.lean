module

public import SteklovLean.FullChartPhysicalSobolevReindex
public import SteklovLean.FullChartPhysicalBoundaryH1Equivalence
public import SteklovLean.FullChartPhysicalSobolevAtlasEquivalence

@[expose] public section

/-!
# Physical boundary H¹ is independent of the original countable atlas

The common-cover construction retains all original finite data and scales.
The full H¹ equivalence preserves physical fields under canonical L² transport.
Together with the fractional equivalences it respects both adjacent inclusions.
-/

noncomputable section

open Manifold Set Function MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryCoverEnlargement FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure
open FullChartPhysicalSobolevReindex ImmersionCoordinates

private theorem compose_common_equivalences {UA UB VA VB X Y Z : Type*}
    [NormedAddCommGroup UA] [Module ℝ UA] [NormedAddCommGroup UB] [Module ℝ UB]
    [NormedAddCommGroup VA] [Module ℝ VA] [NormedAddCommGroup VB] [Module ℝ VB]
    (R : Y → X) (I : X → Z) (hI : Injective I) (J : Y → Z) (hR : ∀ y, I (R y) = J y)
    (p : UA → X) (q : UB → Y) (p' : VA → Z) (q' : VB → Z)
    (E : UA ≃L[ℝ] VA) (F : UB ≃L[ℝ] VB) (T : VB ≃L[ℝ] VA)
    (hE : ∀ u, p' (E u) = I (p u)) (hF : ∀ u, q' (F u) = J (q u))
    (hT : ∀ v, p' (T v) = q' v) :
    ∃ D : UB ≃L[ℝ] UA, ∀ u, p (D u) = R (q u) := by
  refine ⟨F.trans (T.trans E.symm), fun u ↦ hI ?_⟩
  change I (p (E.symm (T (F u)))) = I (R (q u))
  rw [← hE, E.apply_symm_apply, hT, hF, hR]

private theorem ranges_eq_of_equiv {X Y Z : Type*} (p : X → Z) (q : Y → Z)
    (D : Y ≃ X) (hD : ∀ u, p (D u) = q u) : range p = range q := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨D.symm x, (hD (D.symm x)).symm.trans (congrArg p (D.apply_symm_apply x))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨D y, hD y⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C D : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r r' : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P}
  {P' : Fin r' → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) D}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) D P'} {scale scale' : ℝ}
  (A : Localization e C F hboundary P Q scale)
  (B : Localization e D F hboundary P' Q' scale')

/-- All original full countable atlases give the same complete physical H¹
space up to a continuous linear equivalence preserving actual fields. -/
theorem exists_one_equivalence [SecondCountableTopology M] :
    ∃ T : B.Space (by norm_num : (0 : ℝ) ≤ 1) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1),
      ∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1) (T u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u) := by
  let K := join C D
  obtain ⟨AK, hAK⟩ := exists_reindexed_localization A
    (fun n ↦ Equiv.natSumNatEquivNat (Sum.inl n)) (join_left C D)
  obtain ⟨BK, hBK⟩ := exists_reindexed_localization B
    (fun n ↦ Equiv.natSumNatEquivNat (Sum.inr n)) (join_right C D)
  let EA := spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 1)
  have hEA := physical_spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 1)
  let EB := spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 1)
  have hEB := physical_spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨U, hU⟩ := FullChartPhysicalSobolevOverlap.exists_one_equivalence AK BK
  exact compose_common_equivalences
    (boundaryL2Change e D C F hboundary) (boundaryL2Change e C K F hboundary)
    (boundaryL2Change e C K F hboundary).injective (boundaryL2Change e D K F hboundary)
    (boundaryL2Change_comp e D C F hboundary K)
    (A.physical (by norm_num : (0 : ℝ) ≤ 1)) (B.physical (by norm_num : (0 : ℝ) ≤ 1))
    (AK.physical (by norm_num : (0 : ℝ) ≤ 1)) (BK.physical (by norm_num : (0 : ℝ) ≤ 1))
    EA.toContinuousLinearEquiv EB.toContinuousLinearEquiv U hEA hEB hU

/-- Membership of physical H¹, including arbitrary non-trace fields, is
independent of the original countable atlas and all its finite descriptions. -/
theorem one_physical_ranges_eq [SecondCountableTopology M] :
    range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) =
      range ((boundaryL2Change e D C F hboundary).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.physical (by norm_num : (0 : ℝ) ≤ 1))) := by
  obtain ⟨T, hT⟩ := exists_one_equivalence A B
  exact ranges_eq_of_equiv _ _ T.toEquiv hT

set_option maxHeartbeats 800000 in
/-- The physical changes at H¹/², H¹ and H³/² coexist and commute with the
two neighboring inclusions. Every change is derived from original geometry. -/
theorem exists_coherent_equivalences [SecondCountableTopology M] :
    ∃ (T12 : B.Space (by norm_num : (0 : ℝ) ≤ 1 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (T1 : B.Space (by norm_num : (0 : ℝ) ≤ 1) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1))
      (T32 : B.Space (by norm_num : (0 : ℝ) ≤ 3 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2) (T12 u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u)) ∧
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1) (T1 u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u)) ∧
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) (T32 u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u)) ∧
      (∀ u, T12 (B.inclusion (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) u) =
        A.inclusion (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (T1 u)) ∧
      ∀ u, T1 (B.inclusion (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2) u) =
        A.inclusion (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2) (T32 u) := by
  obtain ⟨T12, T32, h12, h32⟩ := FullChartPhysicalSobolevAtlasEquivalence.exists_fractional_equivalences A B
  obtain ⟨T1, h1⟩ := exists_one_equivalence A B
  refine ⟨T12, T1, T32, h12, h1, h32, ?_, ?_⟩
  · exact FullChartPhysicalSobolevAtlasEquivalence.transfer_inclusion_commutes A B
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      T12.toContinuousLinearMap T1.toContinuousLinearMap h12 h1
  · exact FullChartPhysicalSobolevAtlasEquivalence.transfer_inclusion_commutes A B
      (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      T1.toContinuousLinearMap T32.toContinuousLinearMap h1 h32

end SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence

/-- info: 'SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.exists_one_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.exists_one_equivalence

/-- info: 'SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.one_physical_ranges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.one_physical_ranges_eq

/-- info: 'SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.exists_coherent_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence.exists_coherent_equivalences
