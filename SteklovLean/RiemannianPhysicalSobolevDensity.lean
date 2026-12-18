module

public import SteklovLean.RiemannianPhysicalSobolevSpace
public import SteklovLean.RiemannianBoundaryReturningFamily
public import SteklovLean.BoundaryMeasurePhysicalSobolevDensity

@[expose] public section

/-!
# Dense intrinsic physical Sobolev core

For every genuine intrinsic boundary localization, physical `H³/²` is dense
in physical `H¹`.  The proof uses the actual Riemannian boundary measure,
patchwise return maps, smooth plateaus, and finite Fourier density.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalSobolevDensity

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace BoundaryMeasureSobolevSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : Bundle.ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => boundaryMeasure e C g hboundary

/-- The geometric inclusion from intrinsic physical `H³/²` to intrinsic
physical `H¹` has dense range. -/
theorem denseRange_inclusion
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hboundary P Q scale) :
    DenseRange (A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)) := by
  obtain ⟨R⟩ := exists_plateau Q
  have hwindow (i : Fin r) :
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
          coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp (A.support_margin i t ht)
    have hp := mul_pos A.positive_scale Real.pi_pos
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨T, hT⟩ := RiemannianBoundaryReturningFamily.exists_returning_family
    e C g hboundary P A.positive_scale hwindow
  have hν : ∀ᵐ p ∂ν,
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C g hboundary).2.1]
    exact ae_restrict_mem
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞) (by simp)).measurableSet
  exact BoundaryMeasurePhysicalSobolevDensity.denseRange_inclusion A R T hT hν

end SteklovLean.RiemannianPhysicalSobolevDensity

/-- info: 'SteklovLean.RiemannianPhysicalSobolevDensity.denseRange_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSobolevDensity.denseRange_inclusion
