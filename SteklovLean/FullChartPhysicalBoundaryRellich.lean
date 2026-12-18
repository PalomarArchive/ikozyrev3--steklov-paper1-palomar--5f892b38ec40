module

public import SteklovLean.FullChartPhysicalSobolevScale
public import SteklovLean.BoundaryRellichEmbedding

@[expose] public section

/-!
# Compact physical boundary inclusion from finite localization

The original coefficient Rellich theorem yields compact synthesis at order one.
A finite family remains compact, and the proved physical reconstruction transfers
this to the actual boundary L² field. Empty finite families are allowed.
This is a boundary Sobolev inclusion, separate from the interior W¹,² trace theorem.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace SteklovLean.FiniteCircleSobolevSynthesis

open BoundaryCircle BoundaryRealL2

private theorem compact_pi {ι W : Type*} [Finite ι] [Zero W] [TopologicalSpace W]
    {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (f : ∀ i, W → Z i) (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun w i ↦ f i w) := by
  choose K hK hF using hf
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hF] with w hw
  exact fun i _ ↦ hw i

/-- Actual order-one real circle synthesis is compact by coefficient Rellich. -/
theorem isCompact_circleSynthesis_one :
    IsCompactOperator (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)) := by
  have h := (isCompactOperator_conjugateSymmetricFiniteHsInclusion (κ := Unit)).clm_comp
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 0))
  have he : (fun f : ConjugateSymmetricFiniteHs Unit 1 ↦
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 0)
        (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1) f)) =
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) := by
    funext f
    exact circleSynthesis_inclusion (by norm_num) (by norm_num) (by norm_num) f
  exact he ▸ h

/-- Finite synthesis is compact even for an empty local family. -/
theorem isCompact_synthesis_one (r : ℕ) :
    IsCompactOperator (synthesis (by norm_num : (0 : ℝ) ≤ 1) r) := by
  have h (i : Fin r) : IsCompactOperator (fun f : Data r 1 ↦
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (f i)) :=
    isCompact_circleSynthesis_one.comp_clm
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit 1) i)
  exact compact_pi _ h

end SteklovLean.FiniteCircleSobolevSynthesis

namespace SteklovLean.FullChartPhysicalSobolevSpace.Localization

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartGlobalBoundaryMeasure ImmersionCoordinates FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)

/-- Physical projection factors through the actual finite synthesis and its
proved bounded reconstruction, at every nonnegative order. -/
theorem physical_eq_reconstruct {s : ℝ} (hs : 0 ≤ s) :
    A.physical hs = A.reconstruct.comp ((synthesis hs r).comp (A.localData hs)) := by
  apply ContinuousLinearMap.ext
  intro u
  change A.physical hs u = A.reconstruct (synthesis hs r (A.localData hs u))
  rw [A.synthesis_localData]
  exact (congrArg (fun T : BoundaryL2 e C F hboundary →L[ℝ] BoundaryL2 e C F hboundary ↦
    T (A.physical hs u)) A.left_inverse).symm

/-- The actual order-one boundary inclusion is compact for every constructed
physical description, without assuming compactness of any physical operator. -/
theorem isCompact_physical_one :
    IsCompactOperator (A.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  rw [A.physical_eq_reconstruct]
  exact ((isCompact_synthesis_one r).comp_clm (A.localData (by norm_num))).clm_comp A.reconstruct

set_option synthInstance.maxHeartbeats 100000 in
/-- Every higher-order physical Sobolev inclusion into actual L² is compact. -/
theorem isCompact_physical_of_one_le {s : ℝ} (hs : 0 ≤ s) (h1s : 1 ≤ s) :
    IsCompactOperator (A.physical hs) := by
  have h := A.isCompact_physical_one.comp_clm (A.inclusion (by norm_num) hs h1s)
  have he : (fun u : A.Space hs ↦ A.physical (by norm_num : (0 : ℝ) ≤ 1)
      (A.inclusion (by norm_num) hs h1s u)) = A.physical hs := by
    funext u
    exact A.physical_inclusion (by norm_num) hs h1s u
  exact he ▸ h

end SteklovLean.FullChartPhysicalSobolevSpace.Localization

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.isCompact_circleSynthesis_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.isCompact_circleSynthesis_one

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.isCompact_synthesis_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.isCompact_synthesis_one

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_eq_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_eq_reconstruct

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.isCompact_physical_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.isCompact_physical_one

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.isCompact_physical_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.isCompact_physical_of_one_le
