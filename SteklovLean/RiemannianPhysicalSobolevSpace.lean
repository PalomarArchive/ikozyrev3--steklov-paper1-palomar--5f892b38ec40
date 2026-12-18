module

public import SteklovLean.RiemannianBoundaryL2Reconstruction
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
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalSobolevSpace

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem RiemannianBoundaryL2Reconstruction
open BoundaryLinePeriodization FiniteCircleSobolevSynthesis
open FullChartGlobalBoundaryMeasure (coreBoundary)
open BoundaryPatchCommonWindow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) (scale : ℝ)

local notation "ν" => boundaryMeasure e C g hboundary
local notation "X" => BoundaryL2 e C g hboundary
local notation "Y" => BoundaryRealL2.CircleL2

/-- A true finite physical localization and its proved bounded reconstruction. -/
abbrev Localization := BoundaryMeasureSobolevSpace.Localization e C ν P Q scale

/-- The earlier geometric construction supplies this data at the prescribed
cover, partition and admissible scale, without additional analytical premises. -/
theorem exists_localization (hs : 0 < scale)
    (hmid : ∀ i t, t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) → |t| < scale * Real.pi / 2) :
    Nonempty (Localization e C g hboundary P Q scale) := by
  classical
  have hwindow (i : Fin r) : boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp (hmid i t ht)
    have hp := mul_pos hs Real.pi_pos
    constructor <;> nlinarith [hm.1, hm.2]
  obtain ⟨L, R, hsum, hL, _⟩ := exists_reconstructing_family e C g hboundary P Q hs hwindow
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
      lower < scale ∧ Nonempty (Localization e C g hboundary P Q scale) := by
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
  exact ⟨r, P, Q, 3 * base, hc, by linarith, exists_localization e C g hboundary P Q _ hs hmid⟩

end SteklovLean.RiemannianPhysicalSobolevSpace

/-- info: 'SteklovLean.RiemannianPhysicalSobolevSpace.exists_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSobolevSpace.exists_localization

/-- info: 'SteklovLean.RiemannianPhysicalSobolevSpace.exists_finite_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSobolevSpace.exists_finite_localization
