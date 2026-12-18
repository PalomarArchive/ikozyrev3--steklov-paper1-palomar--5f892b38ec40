module

public import SteklovLean.FullChartPhysicalBoundaryH1AtlasEquivalence

@[expose] public section

/-!
# Atlas invariance of dense physical Sobolev inclusions

Coherent continuous linear equivalences at two Sobolev orders transport density of the
order-lowering inclusion in both directions.  Applying the geometric atlas equivalences reduces
density of physical `H³/² → H¹` to any one convenient finite boundary description.
-/

noncomputable section

open Function Set

namespace SteklovLean.FullChartPhysicalSobolevDenseTransfer

/-- Density of an inclusion is invariant under commuting continuous linear equivalences of its
source and target. -/
theorem denseRange_iff_of_equiv {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (i : X → Y) (i' : X' → Y') (S : X' ≃L[ℝ] X) (T : Y' ≃L[ℝ] Y)
    (hcomm : ∀ x, T (i' x) = i (S x)) : DenseRange i ↔ DenseRange i' := by
  constructor
  · intro hi
    have hcomp : DenseRange (T.symm ∘ i) :=
      T.symm.surjective.denseRange.comp hi T.symm.continuous
    have heq : T.symm ∘ i = i' ∘ S.symm := by
      funext x
      apply T.injective
      simp only [Function.comp_apply, T.apply_symm_apply, hcomm, S.apply_symm_apply]
    rw [heq] at hcomp
    exact DenseRange.of_comp hcomp
  · intro hi'
    have hcomp : DenseRange (T ∘ i') :=
      T.surjective.denseRange.comp hi' T.continuous
    have heq : T ∘ i' = i ∘ S := by
      funext x
      exact hcomm x
    rw [heq] at hcomp
    exact DenseRange.of_comp hcomp

open Manifold MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartPhysicalSobolevSpace ImmersionCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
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

/-- Density of physical `H³/² → H¹` is independent of every finite cover,
partition, scale, localization return map, and original countable atlas. -/
theorem dense_threeHalf_to_one_iff :
    DenseRange (A.inclusion (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (1 : ℝ) ≤ 3 / 2)) ↔
    DenseRange (B.inclusion (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (1 : ℝ) ≤ 3 / 2)) := by
  obtain ⟨T12, T1, T32, h12, h1, h32, hcomm12, hcomm32⟩ :=
    FullChartPhysicalBoundaryH1AtlasEquivalence.exists_coherent_equivalences A B
  exact denseRange_iff_of_equiv
    (A.inclusion (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2))
    (B.inclusion (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2))
    T32 T1 hcomm32

end SteklovLean.FullChartPhysicalSobolevDenseTransfer

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevDenseTransfer.denseRange_iff_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevDenseTransfer.denseRange_iff_of_equiv

/-- info: 'SteklovLean.FullChartPhysicalSobolevDenseTransfer.dense_threeHalf_to_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevDenseTransfer.dense_threeHalf_to_one_iff

end AxiomCheck
