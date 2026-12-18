module

public import SteklovLean.FullChartGlobalBoundaryMeasure

@[expose] public section

/-!
# The actual L² isometry under a change of the original countable atlas

The previously proved equality of physical length measures transports the real
L² carriers. The transport preserves the literal representative, norms and
composition. It makes no assertion about Sobolev regularity by itself.
-/

noncomputable section

open Manifold Set Function MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartGlobalBoundaryMeasure

def measureCongr {M : Type*} [MeasurableSpace M] {μ ν : Measure M} (h : μ = ν) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℝ _

private theorem measureCongr_coe {M : Type*} [MeasurableSpace M] {μ ν : Measure M}
    (h : μ = ν) (v : Lp ℝ 2 μ) : (measureCongr h v : M → ℝ) = (v : M → ℝ) := by
  subst ν
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C D : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- Atlas change is a real linear isometry of the actual physical L² carriers. -/
def boundaryL2Change : BoundaryL2 e C F hboundary ≃ₗᵢ[ℝ] BoundaryL2 e D F hboundary :=
  measureCongr (boundaryMeasure_independent_cover e C F D hboundary)

/-- The transport keeps the literal physical representative, hence all a.e. readings. -/
theorem boundaryL2Change_coe (v : BoundaryL2 e C F hboundary) :
    (boundaryL2Change e C D F hboundary v : M → ℝ) = (v : M → ℝ) :=
  measureCongr_coe _ v

/-- No physical class changes when the original atlas is unchanged. -/
theorem boundaryL2Change_self (v : BoundaryL2 e C F hboundary) :
    boundaryL2Change e C C F hboundary v = v := by
  apply Lp.ext
  exact Filter.EventuallyEq.of_eq (boundaryL2Change_coe e C C F hboundary v)

/-- Atlas changes compose on the actual L² field, with no reconstruction choices. -/
theorem boundaryL2Change_comp
    (K : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (v : BoundaryL2 e C F hboundary) :
    boundaryL2Change e D K F hboundary (boundaryL2Change e C D F hboundary v) =
      boundaryL2Change e C K F hboundary v := by
  apply Lp.ext
  exact Filter.EventuallyEq.of_eq (by rw [boundaryL2Change_coe, boundaryL2Change_coe, boundaryL2Change_coe])

/-- Reversing the atlas change is precisely its inverse linear isometry. -/
theorem boundaryL2Change_symm :
    (boundaryL2Change e C D F hboundary).symm = boundaryL2Change e D C F hboundary := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (boundaryL2Change e C D F hboundary).injective
  rw [LinearIsometryEquiv.apply_symm_apply, boundaryL2Change_comp, boundaryL2Change_self]

end SteklovLean.FullChartGlobalBoundaryMeasure

section AxiomCheck

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_coe

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_self

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_comp

/-- info: 'SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalBoundaryMeasure.boundaryL2Change_symm

end AxiomCheck
