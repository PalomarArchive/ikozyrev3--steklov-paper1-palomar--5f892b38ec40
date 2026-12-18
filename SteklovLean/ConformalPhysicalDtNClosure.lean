module

public import SteklovLean.ConformalPhysicalWeakDtN
public import SteklovLean.LinearEmbeddedPMap

@[expose] public section

/-! # Essential self-adjointness of the literal smooth physical DtN

The smooth partial operator is defined from the original coordinate-smooth
boundary carrier, physical L² inclusion and actual bounded harmonic normal
selection. Its definition does not use the weak operator or its resolver.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology LinearPMap
namespace SteklovLean.ConformalPhysicalDtNClosure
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


local notation "Op" => ConformalPhysicalWeakDtN.operator
  p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb

/-- The literal smooth DtN, placed in physical L² without closing it. -/
def smoothOperator : H →ₗ.[ℝ] H :=
  LinearEmbeddedPMap.operator (ι) ((ι).comp (S₀))
    (ConformalSmoothBoundaryL2.toL2_injective (metricAtOne g) hb)

local notation "A₀" => smoothOperator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb

/-- Exact domain: all embedded coordinate-smooth boundary functions. -/
theorem smooth_domain : (A₀).domain = LinearMap.range (ι) := rfl

theorem smooth_apply (f : smoothBoundaryData (M := M)) :
    (A₀) ⟨ι f, ⟨f, rfl⟩⟩ = ι (S₀ f) :=
  LinearEmbeddedPMap.apply_emb (ι) ((ι).comp (S₀))
    (ConformalSmoothBoundaryL2.toL2_injective (metricAtOne g) hb) f _

/-- The independently defined smooth graph is the restriction of the weak graph. -/
theorem smooth_eq_restriction : (A₀) = (Op).S.domRestrict (LinearMap.range (ι)) :=
  LinearEmbeddedPMap.eq_domRestrict (ι) ((ι).comp (S₀))
    (ConformalSmoothBoundaryL2.toL2_injective (metricAtOne g) hb) (Op).S
    (ConformalPhysicalWeakDtN.smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)
    (ConformalPhysicalWeakDtN.smooth_action p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)

/-- The literal smooth DtN is closable and its closure is the constructed
self-adjoint physical L² realization. -/
theorem closure_eq : (A₀).IsClosable ∧ (A₀).closure = (Op).S :=
  LinearEmbeddedPMap.closure_eq (ι) ((ι).comp (S₀))
    (ConformalSmoothBoundaryL2.toL2_injective (metricAtOne g) hb) (Op).S
    (PMapSpectral.SteklovOperator.isClosed (D := Op))
    (ConformalPhysicalWeakDtN.smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)
    (ConformalPhysicalWeakDtN.smooth_action p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)
    (ConformalPhysicalWeakDtN.hasCore_smooth p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)

/-- Essential self-adjointness of the actual smooth operator. -/
theorem closure_isSelfAdjoint : IsSelfAdjoint (A₀).closure := by
  rw [(closure_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).2]
  exact PMapSpectral.SteklovOperator.isSelfAdjoint (D := Op)

/-- Any self-adjoint extension of the same smooth graph is this realization. -/
theorem unique_extension (T : H →ₗ.[ℝ] H) (hT : IsSelfAdjoint T) (hext : (A₀) ≤ T) :
    T = (Op).S :=
  LinearEmbeddedPMap.unique_selfAdjoint_extension (A₀) (Op).S T
    (closure_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).1
    (closure_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).2
    (PMapSpectral.SteklovOperator.isSelfAdjoint (D := Op)) hT hext

end SteklovLean.ConformalPhysicalDtNClosure

/-- info: 'SteklovLean.ConformalPhysicalDtNClosure.smooth_eq_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNClosure.smooth_eq_restriction

/-- info: 'SteklovLean.ConformalPhysicalDtNClosure.closure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNClosure.closure_eq

/-- info: 'SteklovLean.ConformalPhysicalDtNClosure.closure_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNClosure.closure_isSelfAdjoint

/-- info: 'SteklovLean.ConformalPhysicalDtNClosure.unique_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNClosure.unique_extension
