module

public import SteklovLean.FullChartPhysicalSobolevReindex
public import SteklovLean.FullChartPhysicalSobolevEquivalence

@[expose] public section

/-!
# Full physical fractional Sobolev equivalence across original countable atlases

Embed both original chart lists in a common full countable cover, retaining every
original finite patch, weight and scale isometrically. The established finite
comparison in that common cover then compares the original full H12/H32 spaces.
The resulting maps preserve actual physical fields under the canonical L² change.
-/

noncomputable section

open Manifold Set Function MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevAtlasEquivalence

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

set_option maxHeartbeats 1200000 in
/-- For arbitrary original full countable covers of the same manifold, both complete
fractional descriptions are equivalent with unchanged actual physical fields. -/
theorem exists_fractional_equivalences [SecondCountableTopology M] :
    ∃ (T12 : B.Space (by norm_num : (0 : ℝ) ≤ 1 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (T32 : B.Space (by norm_num : (0 : ℝ) ≤ 3 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2) (T12 u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u)) ∧
      ∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) (T32 u) =
        boundaryL2Change e D C F hboundary (B.physical (by norm_num) u) := by
  let K := join C D
  obtain ⟨AK, hAK⟩ := exists_reindexed_localization A
    (fun n ↦ Equiv.natSumNatEquivNat (Sum.inl n)) (join_left C D)
  obtain ⟨BK, hBK⟩ := exists_reindexed_localization B
    (fun n ↦ Equiv.natSumNatEquivNat (Sum.inr n)) (join_right C D)
  let EA12 := spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hEA12 := physical_spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let EA32 := spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hEA32 := physical_spaceEquiv A AK hAK (by norm_num : (0 : ℝ) ≤ 3 / 2)
  let EB12 := spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hEB12 := physical_spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let EB32 := spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hEB32 := physical_spaceEquiv B BK hBK (by norm_num : (0 : ℝ) ≤ 3 / 2)
  obtain ⟨U12, U32, hu12, hu32⟩ := FullChartPhysicalSobolevOverlap.exists_fractional_equivalences AK BK
  obtain ⟨T12, ht12⟩ := compose_common_equivalences
    (boundaryL2Change e D C F hboundary) (boundaryL2Change e C K F hboundary)
    (boundaryL2Change e C K F hboundary).injective (boundaryL2Change e D K F hboundary)
    (boundaryL2Change_comp e D C F hboundary K)
    (A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2)) (B.physical (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (AK.physical (by norm_num : (0 : ℝ) ≤ 1 / 2)) (BK.physical (by norm_num : (0 : ℝ) ≤ 1 / 2))
    EA12.toContinuousLinearEquiv EB12.toContinuousLinearEquiv U12 hEA12 hEB12 hu12
  obtain ⟨T32, ht32⟩ := compose_common_equivalences
    (boundaryL2Change e D C F hboundary) (boundaryL2Change e C K F hboundary)
    (boundaryL2Change e C K F hboundary).injective (boundaryL2Change e D K F hboundary)
    (boundaryL2Change_comp e D C F hboundary K)
    (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) (B.physical (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (AK.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) (BK.physical (by norm_num : (0 : ℝ) ≤ 3 / 2))
    EA32.toContinuousLinearEquiv EB32.toContinuousLinearEquiv U32 hEA32 hEB32 hu32
  exact ⟨T12, T32, ht12, ht32⟩

/-- Physical atlas changes commute with the actual order-lowering inclusion. -/
theorem transfer_inclusion_commutes {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
    (U : B.Space hs →L[ℝ] A.Space hs) (V : B.Space ht →L[ℝ] A.Space ht)
    (hU : ∀ u, A.physical hs (U u) = boundaryL2Change e D C F hboundary (B.physical hs u))
    (hV : ∀ v, A.physical ht (V v) = boundaryL2Change e D C F hboundary (B.physical ht v))
    (v : B.Space ht) : U (B.inclusion hs ht hst v) = A.inclusion hs ht hst (V v) := by
  apply A.physical_injective hs
  rw [hU, B.physical_inclusion, A.physical_inclusion, hV]

set_option maxHeartbeats 800000 in
/-- All physical fractional fields agree under the canonical physical L² transport,
including fields that are not outputs of an original interior trace operator. -/
theorem fractional_physical_ranges_eq [SecondCountableTopology M] :
    range (A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2)) =
      range ((boundaryL2Change e D C F hboundary).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.physical (by norm_num : (0 : ℝ) ≤ 1 / 2))) ∧
    range (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) =
      range ((boundaryL2Change e D C F hboundary).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.physical (by norm_num : (0 : ℝ) ≤ 3 / 2))) := by
  obtain ⟨T12, T32, ht12, ht32⟩ := exists_fractional_equivalences A B
  exact ⟨ranges_eq_of_equiv _ _ T12.toEquiv ht12, ranges_eq_of_equiv _ _ T32.toEquiv ht32⟩

/-- Actual physical preservation uniquely determines the full atlas equivalence. -/
theorem equivalence_unique {s : ℝ} (hs : 0 ≤ s)
    (T T' : B.Space hs ≃L[ℝ] A.Space hs)
    (hT : ∀ u, A.physical hs (T u) = boundaryL2Change e D C F hboundary (B.physical hs u))
    (hT' : ∀ u, A.physical hs (T' u) = boundaryL2Change e D C F hboundary (B.physical hs u)) : T = T' := by
  apply ContinuousLinearEquiv.ext
  funext u
  exact A.physical_injective hs ((hT u).trans (hT' u).symm)

end SteklovLean.FullChartPhysicalSobolevAtlasEquivalence

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.exists_fractional_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.exists_fractional_equivalences

/-- info: 'SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.transfer_inclusion_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.transfer_inclusion_commutes

/-- info: 'SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.fractional_physical_ranges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.fractional_physical_ranges_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.equivalence_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevAtlasEquivalence.equivalence_unique

end AxiomCheck
