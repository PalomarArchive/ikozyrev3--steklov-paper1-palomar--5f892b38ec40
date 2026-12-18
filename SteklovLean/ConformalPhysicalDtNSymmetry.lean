module

public import SteklovLean.ConformalBoundedNormalPairing
public import SteklovLean.ConformalPhysicalDtN
public import SteklovLean.ConformalSmoothBoundaryL2

@[expose] public section

/-! # Symmetry and positivity of the literal physical reference DtN -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalDtNSymmetry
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
local notation "normal" => normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) g

/-- Exact physical integral reading of the actual constructed reference
operator on smooth boundary data, in the same faithful L2 pairing as Psi. -/
theorem pairing_dtn_eq (f h : smoothBoundaryData (M := M)) :
    pairing (metricAtOne g) hb (S₀ f) h =
      ∫ q, normal (L f).1 q * (L h).1 q ∂ν := by
  rw [pairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ConformalBoundaryMeasure.ae_mem_boundary (metricAtOne g) hb] with q hq
  have hf : zeroExtension (S₀ f).1 q = normal (L f).1 q :=
    (zeroExtension_at_boundary (S₀ f).1 ⟨q, hq⟩).trans
      (ConformalPhysicalDtN.dtn_apply p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f ⟨q, hq⟩)
  have ht : (L h).1 q = h.1 ⟨q, hq⟩ :=
    congrArg (fun a : smoothBoundaryData (M := M) ↦ a.1 ⟨q, hq⟩)
      (trace_boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos h)
  have hh : zeroExtension h.1 q = (L h).1 q :=
    (zeroExtension_at_boundary h.1 ⟨q, hq⟩).trans ht.symm
  exact congrArg₂ (fun a b : ℝ ↦ a * b) hf hh

/-- Symmetry of the original geometric smooth DtN, with no assumed reference
symmetry or weak/compact operator identification as a premise. -/
theorem symmetric (f h : smoothBoundaryData (M := M)) :
    pairing (metricAtOne g) hb (S₀ f) h = pairing (metricAtOne g) hb f (S₀ h) := by
  have H := ConformalBoundedNormalPairing.pairing_properties
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos (L f) (L h)
  calc
    _ = ∫ q, normal (L f).1 q * (L h).1 q ∂ν :=
      pairing_dtn_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb f h
    _ = ∫ q, normal (L h).1 q * (L f).1 q ∂ν := H.2.1
    _ = pairing (metricAtOne g) hb (S₀ h) f :=
      (pairing_dtn_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb h f).symm
    _ = _ := real_inner_comm _ _

/-- The quadratic form of the literal original reference DtN is nonnegative. -/
theorem nonneg (f : smoothBoundaryData (M := M)) :
    0 ≤ pairing (metricAtOne g) hb (S₀ f) f := by
  rw [pairing_dtn_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb]
  exact (ConformalBoundedNormalPairing.pairing_properties
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos (L f) (L f)).2.2

end SteklovLean.ConformalPhysicalDtNSymmetry

/-- info: 'SteklovLean.ConformalPhysicalDtNSymmetry.pairing_dtn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNSymmetry.pairing_dtn_eq

/-- info: 'SteklovLean.ConformalPhysicalDtNSymmetry.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNSymmetry.symmetric

/-- info: 'SteklovLean.ConformalPhysicalDtNSymmetry.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalDtNSymmetry.nonneg
