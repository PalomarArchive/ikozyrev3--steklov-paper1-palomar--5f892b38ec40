module

public import SteklovLean.ConformalPhysicalRobinResponse

@[expose] public section

/-! # A self-adjoint L² realization extending the original smooth DtN

Its domain is the honest range of the constructed compact Robin response.
Every smooth boundary datum lies in that domain and the action is the original
physical normal derivative. The independent identification with physical H¹
remains a separate obligation; smooth data are proved to form a graph core.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology LinearPMap
namespace SteklovLean.ConformalPhysicalWeakDtN
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalNormalDerivativeFormula ConformalSmoothNormalTrace FullChartAffineWeakJet
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))

open ConformalBoundaryChartMeasure ConformalDirichletModelTransport
open FullChartBoundaryParameter FinitePunctureChartedSpace

open FinitePunctureBoundary

open ConformalBoundedDirichletOperator ConformalSmoothNormalTrace

open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
variable
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (hb : IsCompact ((𝓡∂ 2).boundary M))
local notation "S₀" => ConformalPhysicalDtN.dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "L" => boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "ν" => ConformalBoundaryMeasure.measure (metricAtOne g) hb
local notation "ι" => toL2 (metricAtOne g) hb


local notation "H" => Lp ℝ 2 ν

/-- Choose the proved geometric response, once for all boundary data. -/
def response : H →L[ℝ] H :=
  (ConformalPhysicalRobinResponse.exists_response
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).choose

local notation "K" => response p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb

theorem response_properties :
    IsCompactOperator (K) ∧ IsSelfAdjoint (K) ∧ Function.Injective (K) ∧ DenseRange (K) ∧
      (∀ x, 0 ≤ inner ℝ (x - K x) (K x)) ∧
      (CompactResolverOperator.shiftedInverse (K)).HasCore (LinearMap.range (ι)) ∧
      ∀ f : smoothBoundaryData (M := M), K (ι (S₀ f) + ι f) = ι f :=
  (ConformalPhysicalRobinResponse.exists_response
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).choose_spec

local notation "hK" => response_properties p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb

/-- The full operator with the actual compact resolver at `-1`. -/
def operator : PMapSpectral.SteklovOperator (H) :=
  CompactResolverOperator.operator (K) (hK).1 (hK).2.1 (hK).2.2.1 (hK).2.2.2.1

local notation "Op" => operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb

/-- The exact domain before the separate Sobolev identification. -/
theorem domain_eq_range : (Op).S.domain = LinearMap.range (K).toLinearMap :=
  CompactResolverOperator.shiftedInverse_domain (K)

theorem isSelfAdjoint : IsSelfAdjoint (Op).S :=
  PMapSpectral.SteklovOperator.isSelfAdjoint (D := Op)

theorem formBddBelow_zero : (Op).FormBddBelow 0 :=
  CompactResolverOperator.operator_formBddBelow_zero (K) (hK).1 (hK).2.1
    (hK).2.2.1 (hK).2.2.2.1 (hK).2.2.2.2.1

theorem resolvent_eq : (Op).R = K := rfl

theorem resolvent_shift : (Op).lam = 1 := rfl

/-- The entire original coordinate-smooth boundary space is a graph core. -/
theorem hasCore_smooth : (Op).S.HasCore (LinearMap.range (ι)) :=
  (hK).2.2.2.2.2.1

/-- All original coordinate-smooth boundary functions belong to the domain. -/
theorem smooth_mem_domain (f : smoothBoundaryData (M := M)) :
    ι f ∈ (Op).S.domain := by
  rw [← (hK).2.2.2.2.2.2 f]
  exact CompactResolverOperator.mem_shiftedInverse_domain (K) _

/-- Exact agreement with the literal physical smooth operator of the article. -/
theorem smooth_action (f : smoothBoundaryData (M := M)) :
    (Op).S ⟨ι f, smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb f⟩ =
      ι (S₀ f) := by
  have hr := (hK).2.2.2.2.2.2 f
  have heq :
      (⟨ι f, smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb f⟩ :
        (Op).S.domain) = CompactResolverOperator.resolverValue (K) (ι (S₀ f) + ι f) :=
    Subtype.ext hr.symm
  rw [heq]
  change CompactResolverOperator.shiftedInverse (K)
    (CompactResolverOperator.resolverValue (K) (ι (S₀ f) + ι f)) = _
  rw [CompactResolverOperator.shiftedInverse_apply_resolver _ (hK).2.2.1, hr]
  abel

end SteklovLean.ConformalPhysicalWeakDtN

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.operator

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.domain_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.domain_eq_range

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.isSelfAdjoint

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.formBddBelow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.formBddBelow_zero

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.smooth_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.smooth_mem_domain

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.smooth_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.smooth_action

/-- info: 'SteklovLean.ConformalPhysicalWeakDtN.hasCore_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalWeakDtN.hasCore_smooth
