module

public import SteklovLean.FullChartBoundaryL2Reconstruction
public import SteklovLean.BoundaryMeasureSobolevSpace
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
Equivalence of descriptions under different localizations is a later theorem.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPhysicalSobolevSpace

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem FullChartBoundaryL2Reconstruction
open ImmersionCoordinates BoundaryLinePeriodization FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) (scale : ℝ)

local notation "ν" => boundaryMeasure e C F hboundary
local notation "X" => BoundaryL2 e C F hboundary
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

/-- The earlier geometric construction supplies this data at the prescribed
cover, partition and admissible scale, without additional analytical premises. -/
theorem exists_localization (hs : 0 < scale)
    (hmid : ∀ i t, t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) → |t| < scale * Real.pi / 2) :
    Nonempty (Localization e C F hboundary P Q scale) := by
  classical
  have hwindow (i : Fin r) : boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp (hmid i t ht)
    have hp := mul_pos hs Real.pi_pos
    constructor <;> nlinarith [hm.1, hm.2]
  obtain ⟨L, R, hsum, hL, _⟩ := exists_reconstructing_family e C F hboundary P Q hs hwindow
  let A := ContinuousLinearMap.pi L
  let B : (Fin r → Y) →L[ℝ] X := ∑ i, (R i).comp (ContinuousLinearMap.proj i)
  refine ⟨⟨hs, hmid, A, B, ?_, hL⟩⟩
  apply ContinuousLinearMap.ext
  intro v
  change (∑ i, (R i).comp (ContinuousLinearMap.proj i)) (A v) = v
  simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, A, ContinuousLinearMap.id_apply] using
      congrArg (fun T : X →L[ℝ] X ↦ T v) hsum

/-- The original compact-boundary geometry constructs a full description,
with the cover and smooth partition included and scale above any given bound. -/
theorem exists_finite_localization [SecondCountableTopology M] (lower : ℝ) :
    ∃ (r : ℕ) (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
      (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) (scale : ℝ),
      (∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region) ∧
      lower < scale ∧ Nonempty (Localization e C F hboundary P Q scale) := by
  obtain ⟨r, P, hc, ⟨Q⟩⟩ := exists_finite_partition ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  obtain ⟨base, hb, hl, hw⟩ := exists_common_window e C P lower
  have hs : 0 < 3 * base := by positivity
  have hmid (i : Fin r) (t : ℝ)
      (ht : t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
        coreBoundary e C (P i)) : |t| < (3 * base) * Real.pi / 2 := by
    have h := hw i ht
    have hab : |t| ≤ base * Real.pi := by
      rw [abs_le]
      constructor <;> nlinarith [h.1, h.2]
    nlinarith [mul_pos hb Real.pi_pos]
  exact ⟨r, P, Q, 3 * base, hc, by linarith, exists_localization e C F hboundary P Q _ hs hmid⟩

namespace Localization

variable {e C F hboundary P Q scale} (A : Localization e C F hboundary P Q scale)
  {s t : ℝ} (hs : 0 ≤ s)

/-- The existing induced-metric localization has the same physical measure,
operators and readings in the general construction. -/
def toMeasured : BoundaryMeasureSobolevSpace.Localization e C ν P Q scale :=
  ⟨A.positive_scale, A.support_margin, A.localize, A.reconstruct, A.left_inverse, A.reading⟩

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
        q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) (parameter scale θ)) :=
  A.toMeasured.local_reading hs v q hv i

/-- Membership is precisely local regularity of the actual localized physical field. -/
theorem mem_range_physical (v : X) : v ∈ Set.range (A.physical hs) ↔
    ∀ i, ∃ f : BoundaryCircle.ConjugateSymmetricFiniteHs Unit s,
      circleSynthesis hs f = A.localize v i :=
  A.toMeasured.mem_range_physical hs v

/-- The actual physical energy plus the original finite local Sobolev energies. -/
theorem norm_sq (v : A.Space hs) :
    ‖v‖ ^ 2 = ‖A.physical hs v‖ ^ 2 + ∑ i, ‖A.localData hs v i‖ ^ 2 :=
  A.toMeasured.norm_sq hs v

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
        ∑ i, ‖A.localData hs v i‖ ^ 2 :=
  A.toMeasured.norm_comparison hs v

end Localization

end SteklovLean.FullChartPhysicalSobolevSpace

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.exists_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.exists_localization

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.exists_finite_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.exists_finite_localization

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.Space

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.completeSpace_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.completeSpace_space

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_injective

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.synthesis_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.synthesis_localData

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.local_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.local_reading

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.mem_range_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.mem_range_physical

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_sq

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.inner_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_physical_le

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_comparison

end AxiomCheck
