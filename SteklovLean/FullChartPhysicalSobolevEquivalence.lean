module

public import SteklovLean.FullChartPhysicalSobolevTransfer

@[expose] public section

/-!
# Equivalence of the full physical fractional Sobolev descriptions

Different finite covers, partitions, chart centres and scales in the same
original countable atlas define the same actual physical fields, with equivalent
complete norms. The equivalences preserve physical fields and order inclusion.
A change of the original countable atlas itself is not asserted here.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure ImmersionCoordinates
open BoundaryRealL2 BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale FiniteCircleSobolevSynthesis

private theorem equiv_of_transfers {X Y Z : Type*}
    [NormedAddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [Module ℝ Z]
    (p : X →L[ℝ] Z) (q : Y →L[ℝ] Z) (hp : Injective p) (hq : Injective q)
    (U : Y →L[ℝ] X) (V : X →L[ℝ] Y)
    (hU : ∀ u, p (U u) = q u) (hV : ∀ v, q (V v) = p v) :
    ∃ D : Y ≃L[ℝ] X, ∀ u, p (D u) = q u := by
  have hleft : LeftInverse V U := fun u ↦ hq ((hV (U u)).trans (hU u))
  have hright : RightInverse V U := fun v ↦ hp ((hU (V v)).trans (hV v))
  exact ⟨ContinuousLinearEquiv.equivOfInverse U V hleft hright, fun u ↦ hU u⟩

private theorem ranges_eq_of_equiv {X Y Z : Type*}
    (p : X → Z) (q : Y → Z) (D : Y ≃ X) (hD : ∀ u, p (D u) = q u) :
    range p = range q := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨D.symm x, ((hD (D.symm x)).symm.trans (congrArg p (D.apply_symm_apply x)))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨D y, hD y⟩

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
  (B : Localization e C F hboundary P' Q' scale')

/-- Any physical transfers commute with the already constructed order inclusion. -/
theorem transfer_inclusion_commutes {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
    (U : B.Space hs →L[ℝ] A.Space hs) (V : B.Space ht →L[ℝ] A.Space ht)
    (hU : ∀ u, A.physical hs (U u) = B.physical hs u)
    (hV : ∀ v, A.physical ht (V v) = B.physical ht v) (v : B.Space ht) :
    U (B.inclusion hs ht hst v) = A.inclusion hs ht hst (V v) := by
  apply A.physical_injective hs
  rw [hU, B.physical_inclusion, A.physical_inclusion, hV]

set_option maxHeartbeats 800000 in
/-- Both full fractional spaces are continuously linearly equivalent under any
finite changes within the original countable atlas, preserving each physical field. -/
theorem exists_fractional_equivalences [SecondCountableTopology M] :
    ∃ (D12 : B.Space (by norm_num : (0 : ℝ) ≤ 1 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (D32 : B.Space (by norm_num : (0 : ℝ) ≤ 3 / 2) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      (∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2) (D12 u) = B.physical (by norm_num) u) ∧
      ∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) (D32 u) = B.physical (by norm_num) u := by
  obtain ⟨U12, U32, hu12, hu32⟩ := exists_fractional_transfers A B
  obtain ⟨V12, V32, hv12, hv32⟩ := exists_fractional_transfers B A
  obtain ⟨D12, hd12⟩ := equiv_of_transfers (A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (B.physical (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (A.physical_injective (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (B.physical_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)) U12 V12 hu12 hv12
  obtain ⟨D32, hd32⟩ := equiv_of_transfers (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (B.physical (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (A.physical_injective (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (B.physical_injective (by norm_num : (0 : ℝ) ≤ 3 / 2)) U32 V32 hu32 hv32
  exact ⟨D12, D32, hd12, hd32⟩

set_option maxHeartbeats 800000 in
/-- Membership of either physical fractional space is independent of all finite
choices in the same atlas, for arbitrary physical L² fields, including non-traces. -/
theorem fractional_physical_ranges_eq [SecondCountableTopology M] :
    range (A.physical (by norm_num : (0 : ℝ) ≤ 1 / 2)) = range (B.physical (by norm_num : (0 : ℝ) ≤ 1 / 2)) ∧
    range (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) = range (B.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) := by
  obtain ⟨D12, D32, hd12, hd32⟩ := exists_fractional_equivalences A B
  exact ⟨ranges_eq_of_equiv _ _ D12.toEquiv hd12, ranges_eq_of_equiv _ _ D32.toEquiv hd32⟩

/-- Preserving the actual physical field uniquely determines the equivalence. -/
theorem equivalence_unique {s : ℝ} (hs : 0 ≤ s)
    (D D' : B.Space hs ≃L[ℝ] A.Space hs)
    (hD : ∀ u, A.physical hs (D u) = B.physical hs u)
    (hD' : ∀ u, A.physical hs (D' u) = B.physical hs u) : D = D' := by
  apply ContinuousLinearEquiv.ext
  funext u
  exact A.physical_injective hs ((hD u).trans (hD' u).symm)

end SteklovLean.FullChartPhysicalSobolevOverlap

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.transfer_inclusion_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.transfer_inclusion_commutes

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_fractional_equivalences

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.fractional_physical_ranges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.fractional_physical_ranges_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.equivalence_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.equivalence_unique

end AxiomCheck
