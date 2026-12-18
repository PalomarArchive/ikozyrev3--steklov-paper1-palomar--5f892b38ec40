module

public import SteklovLean.CompactIntrinsicRobin
public import SteklovLean.RobinEnergyCompactW12
public import SteklovLean.RiemannianRobinLocalL2
public import SteklovLean.CompactBoundaryPartitionCutoff
public import SteklovLean.RiemannianWeakW12CompactTrace

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompactIntrinsicRobinCompact
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open BoundaryInteriorAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The actual Robin completion boundary operator is compact. A genuine
compact cutoff factors it through the existing full weak W12 trace; equality
is proved on unrestricted classical tests and then on their completion. -/
theorem isCompact_boundary (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e A g hb
    let : IsFiniteMeasure ν := (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e A g hb).1
    IsCompactOperator (RobinEnergyCompletion.boundary I μ ν) := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨χ,hχ,hχc,hχone⟩ := CompactBoundaryPartitionCutoff.exists_cutoff I A hb
  obtain ⟨L,hL,_⟩ := RiemannianRobinLocalL2.exists_reading e g A hb hχc
    (fun k _ ↦ hcomponent k)
  obtain ⟨R,hR⟩ := RobinEnergyCompactW12.exists_map I (halfSpaceBasis e).addHaar
    (halfSpaceBasis e) ν (hχ.of_le (by simp)) hχc L hL
  obtain ⟨T,hT,hread⟩ := RiemannianWeakW12CompactTrace.exists_global_compact_trace e
    (halfSpaceBasis e).addHaar A g (rho := fun _ : M ↦ 1) (δ := 0)
    continuous_const (fun _ ↦ zero_lt_one) hb
  have hbd : ∀ᵐ p ∂ν, p ∈ (I).boundary M := by
    have hm : ν.restrict ((I).boundary M) = ν :=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e A g hb).2.1
    rw [← hm]
    exact ae_restrict_mem hb.measurableSet
  have htest (u : RobinEnergySeminorm.Test I μ ν) :
      T (R (u : RobinEnergyCompletion.Space I μ ν)) = RobinEnergyCompletion.boundary I μ ν u := by
    rw [hR]
    let v := RobinEnergyCompactW12.cutoffTest I (halfSpaceBasis e).addHaar
      (halfSpaceBasis e) ν (hχ.of_le (by simp)) hχc u
    have hclass := hread (WeakW12Classical.toWeakRaw I (halfSpaceBasis e).addHaar
      (halfSpaceBasis e) v) (fun p ↦ χ p * RobinEnergySeminorm.fn I μ ν u p)
      Filter.EventuallyEq.rfl ((hχ.of_le (by simp)).mul
        ((RobinEnergySeminorm.regular I μ ν u).of_le (by norm_num)))
    apply Lp.ext
    filter_upwards [hclass,RobinEnergyCompletion.boundary_coe_ae I μ ν u,hbd] with p hp hpu hpb
    exact hp.trans (by rw [hχone p hpb,one_mul,hpu])
  have he : T.comp R = RobinEnergyCompletion.boundary I μ ν := by
    apply ContinuousLinearMap.ext
    intro w
    induction w using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u => exact htest u
  rw [← he]
  exact hT.comp_clm R

/-- Compactness holds for the actual response previously constructed from
this same intrinsic metric and boundary measure. -/
theorem isCompact_response
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    IsCompactOperator (CompactIntrinsicRobin.response e A g hb) := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μ : Measure M := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e A g hb
  let : IsFiniteMeasure ν := (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e A g hb).1
  exact RobinBoundaryResponse.isCompact_response I μ ν
    (isCompact_boundary e g A hb hcomponent)

end SteklovLean.CompactIntrinsicRobinCompact

/-- info: 'SteklovLean.CompactIntrinsicRobinCompact.isCompact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinCompact.isCompact_boundary

/-- info: 'SteklovLean.CompactIntrinsicRobinCompact.isCompact_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinCompact.isCompact_response
