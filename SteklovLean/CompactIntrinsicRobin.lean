module

public import SteklovLean.RiemannianGlobalBoundaryMeasure
public import SteklovLean.CompactRobinTraceDensity

@[expose] public section

/-!
# The Robin response on the actual intrinsic measures

The bulk measure is the existing Riemannian volume of `g`; the boundary
measure is the constructed intrinsic length. Reuse the actual Robin energy
completion and its Riesz solution. On a compact surface the resulting
positive contraction is injective with dense range. Compactness is derived
from intrinsic geometry in `CompactIntrinsicRobinCompact`. Identification
of its inverse with the physical H¹ DtN remains a separate obligation.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.CompactIntrinsicRobin

open BoundaryInteriorAtlas FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => boundaryMeasure e C g hb

/-- The actual boundary value of the intrinsic weak Robin solution. -/
def response : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μ : Measure M := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
    (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
  exact RobinBoundaryResponse.response I μ ν

/-- These properties are proved from the metric, compactness and smooth
approximation; no spectral or elliptic-regularity package is an input. -/
theorem properties [CompactSpace M] :
    IsSelfAdjoint (response e C g hb) ∧ ‖response e C g hb‖ ≤ 1 ∧
      (∀ ρ, 0 ≤ inner ℝ (response e C g hb ρ) ρ) ∧
      Injective (response e C g hb) ∧ DenseRange (response e C g hb) := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μ : Measure M := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
    (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
  exact ⟨RobinBoundaryResponse.isSelfAdjoint_response I μ ν,
    RobinBoundaryResponse.norm_response_le I μ ν, RobinBoundaryResponse.nonnegative I μ ν,
    CompactRobinTraceDensity.response_injective_dense e μ ν⟩

/-- The intrinsic Robin response satisfies the sharp factorization inequality
needed to reconstruct a nonnegative Dirichlet-to-Neumann operator. -/
theorem sub_response_inner_response_nonnegative (ρ : Lp ℝ 2 ν) :
    0 ≤ inner ℝ (ρ - response e C g hb ρ) (response e C g hb ρ) := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μ : Measure M := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
    (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
  exact RobinBoundaryResponse.sub_response_inner_response_nonnegative I μ ν ρ

end SteklovLean.CompactIntrinsicRobin

/-- info: 'SteklovLean.CompactIntrinsicRobin.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobin.properties

/-- info: 'SteklovLean.CompactIntrinsicRobin.sub_response_inner_response_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobin.sub_response_inner_response_nonnegative
