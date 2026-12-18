module

public import SteklovLean.RiemannianGlobalBoundaryMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-! # Pointwise boundary vanishing for arbitrary intrinsic metrics

Reuse the exact physical chart measures and their strictly positive intrinsic
length density. Equality almost everywhere of continuous original scalars
therefore detects their actual boundary values, without an immersion.
-/
noncomputable section
open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianBoundaryContinuousZero
open BoundaryInteriorAtlas RiemannianPhysicalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open FullChartBoundaryParameter RiemannianBoundaryLengthMeasure FullChartBoundaryTransition
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : Bundle.ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A continuous scalar zero almost everywhere for the actual induced length
measure vanishes at every physical boundary point. -/
theorem eq_zero_on_boundary {f : M → ℝ} (hf : Continuous f)
    (hz : f =ᵐ[boundaryMeasure e C g hboundary] 0) :
    ∀ p ∈ (I).boundary M, f p = 0 := by
  intro p hp
  let z := extChartAt I p p
  have hzt : z ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hzf : z ∈ frontier (range I) := by
    exact hp
  have hchart : f =ᵐ[chartMeasure e z p g] 0 := by
    have h := ae_restrict_of_ae (s := (chartAt (EuclideanHalfSpace 2) p).source) hz
    rw [(boundaryMeasure_spec e C g hboundary).2.2 p z hzf] at h
    exact h
  have hparam := ae_of_ae_map (aemeasurable_physicalPoint_length e z p g hzf) hchart
  have hO := isOpen_parameterDomain e z p hzf
  have hline : (fun t ↦ f (physicalPoint e z p t)) =ᵐ[volume.restrict (parameterDomain e z p)] 0 :=
    (ae_lengthMeasure_iff e z p g hzf hO.measurableSet (Subset.rfl) _).mp hparam
  have hc : ContinuousOn (fun t ↦ f (physicalPoint e z p t)) (parameterDomain e z p) := by
    intro t ht
    exact (hf.continuousAt.comp (contMDiffAt_physicalPoint_smooth e z p hzf ht).continuousAt).continuousWithinAt
  have heq := Measure.eqOn_open_of_ae_eq hline hO hc continuousOn_const
  have h := heq (zero_mem_parameterDomain e z p hzt)
  simpa only [Pi.zero_apply, physicalPoint, linePoint, zero_smul, add_zero, z,
    (extChartAt I p).left_inv (mem_extChartAt_source p)] using h

/-- With the paper's boundary condition on every connected component,
a locally constant scalar with zero physical boundary reading is identically zero. -/
theorem eq_zero_of_components_meet_boundary {f : M → ℝ} (hf : IsLocallyConstant f)
    (hz : f =ᵐ[boundaryMeasure e C g hboundary] 0)
    (hcomponents : ∀ p : M, ∃ q ∈ connectedComponent p, q ∈ (I).boundary M) :
    f = 0 := by
  have hb := eq_zero_on_boundary e C g hboundary hf.continuous hz
  funext p
  obtain ⟨q, hq, hqb⟩ := hcomponents p
  exact (hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hq).trans (hb q hqb)

end SteklovLean.RiemannianBoundaryContinuousZero

/-- info: 'SteklovLean.RiemannianBoundaryContinuousZero.eq_zero_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryContinuousZero.eq_zero_on_boundary

/-- info: 'SteklovLean.RiemannianBoundaryContinuousZero.eq_zero_of_components_meet_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryContinuousZero.eq_zero_of_components_meet_boundary
