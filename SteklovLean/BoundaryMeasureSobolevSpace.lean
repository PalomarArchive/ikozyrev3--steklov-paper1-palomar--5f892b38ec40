module

public import SteklovLean.FullChartBoundaryLocalizationSystem
public import SteklovLean.BoundaryLinePeriodization
public import SteklovLean.LocalizedHilbertGraph
public import SteklovLean.FiniteCircleSobolevSynthesis

@[expose] public section

/-!
# Complete Sobolev spaces of actual physical boundary fields

For a geometrically constructed smooth finite localization, the physical
Sobolev space is the closed quadratic compatibility graph of the actual
physical L² class and its existing local Sobolev data. It is a Hilbert space,
its physical inclusion is injective, and membership means precisely that
the genuine localized fields have the prescribed local Sobolev regularity.
This is the measure-independent content of the existing physical Sobolev
construction. Intrinsic geometry must construct the localization and its
reconstruction; a localization is not an assumed final geometric result.
-/

noncomputable section
set_option autoImplicit false

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.BoundaryMeasureSobolevSpace

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLocalizationSystem
open FullChartGlobalBoundaryMeasure (coreBoundary)
open BoundaryLinePeriodization FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (ν : Measure M)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) (scale : ℝ)

local notation "X" => Lp ℝ 2 ν
local notation "Y" => BoundaryRealL2.CircleL2

/-- A true finite physical localization and its proved bounded reconstruction. -/
structure Localization where
  positive_scale : 0 < scale
  support_margin : ∀ i t, t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
    coreBoundary e C (P i) → |t| < scale * Real.pi / 2
  localize : X →L[ℝ] (Fin r → Y)
  reconstruct : (Fin r → Y) →L[ℝ] X
  left_inverse : reconstruct.comp localize = ContinuousLinearMap.id ℝ X
  reading : ∀ i (v : X) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
    (localize v i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
      fun θ ↦ weight e C P Q i (parameter scale θ) *
        q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ))

namespace Localization

variable {e C ν P Q scale} (A : Localization e C ν P Q scale)
  {s t : ℝ} (hs : 0 ≤ s)

/-- Physical boundary fields whose genuine finite localizations have order s,
with the complete quadratic compatibility norm. -/
abbrev Space := LocalizedHilbertGraph.graph (G := Data r s) A.localize (synthesis hs r)

/-- Completeness follows from a closed subspace of actual complete Hilbert spaces. -/
theorem completeSpace_space : CompleteSpace (A.Space hs) := inferInstance

/-- The Sobolev field as an actual class for the canonical physical length measure. -/
def physical : A.Space hs →L[ℝ] X := LocalizedHilbertGraph.physical _ _

/-- The constrained local Sobolev data in their original finite quadratic norm. -/
def localData : A.Space hs →L[ℝ] Data r s := LocalizedHilbertGraph.localData _ _

/-- No two Sobolev elements represent the same physical field. -/
theorem physical_injective : Injective (A.physical hs) :=
  LocalizedHilbertGraph.physical_injective _ _ (synthesis_injective hs r)

/-- Local data synthesize the actual localization of the physical class. -/
theorem synthesis_localData (v : A.Space hs) :
    synthesis hs r (A.localData hs v) = A.localize (A.physical hs v) :=
  (LocalizedHilbertGraph.compatible _ _ v).symm

/-- The local Sobolev data read literal weighted physical fields for every
representative of the original physical class. -/
theorem local_reading (v : A.Space hs) (q : M → ℝ)
    (hv : (A.physical hs v : M → ℝ) =ᵐ[ν] q) (i : Fin r) :
    (circleSynthesis hs (A.localData hs v i) : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[BoundaryRealL2.CircleMeasure] fun θ ↦ weight e C P Q i (parameter scale θ) *
        q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) := by
  have h := congrArg (fun f : Fin r → Y ↦ f i) (A.synthesis_localData hs v)
  change circleSynthesis hs (A.localData hs v i) = A.localize (A.physical hs v) i at h
  rw [h]
  exact A.reading i _ q hv

/-- Membership is precisely local regularity of the actual localized physical field. -/
theorem mem_range_physical (v : X) : v ∈ Set.range (A.physical hs) ↔
    ∀ i, ∃ f : BoundaryCircle.ConjugateSymmetricFiniteHs Unit s,
      circleSynthesis hs f = A.localize v i := by
  dsimp only [physical]
  rw [LocalizedHilbertGraph.mem_range_physical («X» := X) (G := Data r s)
    («Y» := Fin r → Y) A.localize (synthesis hs r) v]
  constructor
  · rintro ⟨g, hg⟩ i
    exact ⟨g i, (congrArg (fun h : Fin r → Y ↦ h i) hg).symm⟩
  · intro h
    choose f hf using h
    refine ⟨WithLp.toLp 2 f, ?_⟩
    funext i
    exact (hf i).symm

/-- The actual physical energy plus the original finite local Sobolev energies. -/
theorem norm_sq (v : A.Space hs) :
    ‖v‖ ^ 2 = ‖A.physical hs v‖ ^ 2 + ∑ i, ‖A.localData hs v i‖ ^ 2 := by
  calc
    _ = ‖A.physical hs v‖ ^ 2 + ‖A.localData hs v‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 v.1
    _ = _ := congrArg (fun a : ℝ ↦ ‖A.physical hs v‖ ^ 2 + a) (norm_data_sq r (A.localData hs v))

/-- The quadratic graph carries the genuine real Hilbert inner product. -/
theorem inner_eq (v w : A.Space hs) :
    inner ℝ v w = inner ℝ (A.physical hs v) (A.physical hs w) +
      inner ℝ (A.localData hs v) (A.localData hs w) := rfl

/-- Inclusion into physical L² is bounded by the actual Sobolev norm. -/
theorem norm_physical_le (v : A.Space hs) : ‖A.physical hs v‖ ≤ ‖v‖ :=
  LocalizedHilbertGraph.norm_physical_le _ _ v

set_option maxHeartbeats 800000 in
/-- The graph norm is equivalent to the sum of local Sobolev energies;
the upper constant comes from the constructed physical reconstruction. -/
theorem norm_comparison (v : A.Space hs) :
    (∑ i, ‖A.localData hs v i‖ ^ 2) ≤ ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ ((‖A.reconstruct‖ * ‖synthesis hs r‖) ^ 2 + 1) *
        ∑ i, ‖A.localData hs v i‖ ^ 2 := by
  constructor
  · rw [A.norm_sq hs v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have hr : A.reconstruct (synthesis hs r (A.localData hs v)) = A.physical hs v := by
      rw [A.synthesis_localData hs v]
      exact congrArg (fun T : X →L[ℝ] X ↦ T (A.physical hs v)) A.left_inverse
    have hp : ‖A.physical hs v‖ ≤ (‖A.reconstruct‖ * ‖synthesis hs r‖) * ‖A.localData hs v‖ := by
      rw [← hr]
      exact (A.reconstruct.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ((synthesis hs r).le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [A.norm_sq hs v]
    have hg := norm_data_sq r (A.localData hs v)
    nlinarith [hsq]

end Localization

end SteklovLean.BoundaryMeasureSobolevSpace

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.Space

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.completeSpace_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.completeSpace_space

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.physical

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.localData

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.physical_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.physical_injective

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.synthesis_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.synthesis_localData

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.local_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.local_reading

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.mem_range_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.mem_range_physical

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_sq

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.inner_eq

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_physical_le

/-- info: 'SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureSobolevSpace.Localization.norm_comparison

end AxiomCheck
