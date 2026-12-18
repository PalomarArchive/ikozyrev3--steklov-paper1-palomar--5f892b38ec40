module

public import SteklovLean.CompactIntrinsicRobinCompact
public import SteklovLean.CompactResolverOperator

@[expose] public section

/-!
# The intrinsic Robin response as an exact unbounded boundary operator

For a compact surface with boundary meeting every connected component, the
intrinsic Robin response `K_g` is compact, self-adjoint, injective and has dense
range.  Hence `K_g⁻¹ - I`, on the honest domain `range K_g`, is a densely
defined self-adjoint operator with compact resolvent `K_g` at `-1`.

This is the geometric `L²(ds_g)` operator supplied by the present variational
construction.  Identifying its exact range domain with the independently
constructed physical `H¹(ds_g)` remains a separate elliptic-regularity
obligation.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.CompactIntrinsicRobinOperator

open BoundaryInteriorAtlas RiemannianGlobalBoundaryMeasure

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
local notation "K" => CompactIntrinsicRobin.response e C g hb

/-- The intrinsic variational boundary operator `K_g⁻¹ - I`, on the exact
algebraic range of the intrinsic Robin response. -/
noncomputable def dtn : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν :=
  CompactResolverOperator.shiftedInverse K

/-- Its domain is exactly the response range, with no carrier replacement. -/
theorem dtn_domain :
    (dtn e C g hb).domain = LinearMap.range (K).toLinearMap :=
  CompactResolverOperator.shiftedInverse_domain K

/-- Every intrinsic Robin response belongs to the exact operator domain. -/
theorem response_mem_domain (ρ : Lp ℝ 2 ν) :
    K ρ ∈ (dtn e C g hb).domain :=
  CompactResolverOperator.mem_shiftedInverse_domain K ρ

/-- The reconstructed operator satisfies the Robin identity on every load. -/
theorem dtn_response_add_response [CompactSpace M] (ρ : Lp ℝ 2 ν) :
    dtn e C g hb (CompactResolverOperator.resolverValue K ρ) + K ρ = ρ := by
  exact CompactResolverOperator.shiftedInverse_add_apply_resolver K
    (CompactIntrinsicRobin.properties e C g hb).2.2.2.1 ρ

/-- Package the actual intrinsic response as the compact resolvent at `-1` of
the exact range-domain operator. -/
noncomputable def operator [CompactSpace M]
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    PMapSpectral.SteklovOperator (Lp ℝ 2 ν) := by
  have hp := CompactIntrinsicRobin.properties e C g hb
  exact CompactResolverOperator.operator K
    (CompactIntrinsicRobinCompact.isCompact_response e g C hb hcomponent)
    hp.1 hp.2.2.2.1 hp.2.2.2.2

/-- The intrinsic range-domain operator is self-adjoint. -/
theorem dtn_isSelfAdjoint [CompactSpace M]
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    IsSelfAdjoint (dtn e C g hb) :=
  PMapSpectral.SteklovOperator.isSelfAdjoint
    (D := operator e C g hb hcomponent)

/-- Its domain is dense in the physical boundary `L²(ds_g)`. -/
theorem dtn_dense_domain [CompactSpace M] :
    Dense ((dtn e C g hb).domain : Set (Lp ℝ 2 ν)) :=
  CompactResolverOperator.shiftedInverse_dense_domain K
    (CompactIntrinsicRobin.properties e C g hb).2.2.2.2

/-- The actual intrinsic range-domain operator is bounded below by `-1` in
quadratic-form sense. This is enough for the ordered spectral conclusions of
the existing `PMapSpectral` API. -/
theorem dtn_lower_bound [CompactSpace M] (x : (dtn e C g hb).domain) :
    -(1 : ℝ) * ‖(x : Lp ℝ 2 ν)‖ ^ 2 ≤
      inner ℝ (dtn e C g hb x) (x : Lp ℝ 2 ν) := by
  have hp := CompactIntrinsicRobin.properties e C g hb
  exact CompactResolverOperator.shiftedInverse_lower_bound K hp.2.2.2.1 hp.2.2.1 x

/-- The intrinsic range-domain operator is nonnegative.  On a response value
`x = Kρ`, its quadratic form is
`⟪ρ-Kρ,Kρ⟫ = ‖B*ρ‖²-‖BB*ρ‖² ≥ 0`, where `B` is the contractive Robin trace. -/
theorem dtn_nonnegative [CompactSpace M] (x : (dtn e C g hb).domain) :
    0 ≤ inner ℝ (dtn e C g hb x) (x : Lp ℝ 2 ν) := by
  have hp := CompactIntrinsicRobin.properties e C g hb
  exact CompactResolverOperator.shiftedInverse_nonnegative K hp.2.2.2.1
    (CompactIntrinsicRobin.sub_response_inner_response_nonnegative e C g hb) x

/-- The nonnegative form bound for the geometric operator package. -/
theorem operator_formBddBelow_zero [CompactSpace M]
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    (operator e C g hb hcomponent).FormBddBelow 0 := by
  have hp := CompactIntrinsicRobin.properties e C g hb
  exact CompactResolverOperator.operator_formBddBelow_zero K
    (CompactIntrinsicRobinCompact.isCompact_response e g C hb hcomponent)
    hp.1 hp.2.2.2.1 hp.2.2.2.2
    (CompactIntrinsicRobin.sub_response_inner_response_nonnegative e C g hb)

/-- The geometric operator package satisfies the explicit Gårding input used
by the spectral enumeration theorem. -/
theorem operator_formBddBelow [CompactSpace M]
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    (operator e C g hb hcomponent).FormBddBelow 1 :=
  dtn_lower_bound e C g hb

/-- The intrinsic Robin response is the compact resolvent carried by the
geometric operator package. -/
theorem operator_resolvent [CompactSpace M]
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    (operator e C g hb hcomponent).R = K := rfl

end SteklovLean.CompactIntrinsicRobinOperator

/-- info: 'SteklovLean.CompactIntrinsicRobinOperator.dtn_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinOperator.dtn_domain

/-- info: 'SteklovLean.CompactIntrinsicRobinOperator.dtn_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinOperator.dtn_isSelfAdjoint

/-- info: 'SteklovLean.CompactIntrinsicRobinOperator.operator_formBddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinOperator.operator_formBddBelow

/-- info: 'SteklovLean.CompactIntrinsicRobinOperator.dtn_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinOperator.dtn_nonnegative

/-- info: 'SteklovLean.CompactIntrinsicRobinOperator.operator_formBddBelow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinOperator.operator_formBddBelow_zero
