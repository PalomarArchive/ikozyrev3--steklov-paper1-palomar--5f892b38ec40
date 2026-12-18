module

public import SteklovLean.FullChartRobinSmoothLoadDensity
public import SteklovLean.RobinBoundaryResponse
public import SteklovLean.AdjointTraceDomainComparison

@[expose] public section

/-!
# Dense physical traces for the compact intrinsic Robin energy space

Reuse smooth approximation from the weighted development. On a compact
manifold every smooth approximating function is an actual Robin test.
Consequently the existing energy trace has dense range, and its Robin
response is injective with dense range. No immersion, DtN operator,
regularity theorem or prescribed resolvent is assumed.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology BoundedContinuousFunction

namespace SteklovLean.CompactRobinTraceDensity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The previously proved smooth approximation applies to any finite
physical measure, including the new intrinsic boundary length measure. -/
theorem dense_smooth (ν : Measure M) [IsFiniteMeasure ν] :
    Dense {v : Lp ℝ 2 ν | ∃ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ hρ.toLp ρ = v} := by
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := (I).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  let T : (M →ᵇ ℝ) →L[ℝ] Lp ℝ 2 ν := BoundedContinuousFunction.toLp 2 ν ℝ
  have hd := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 2) ν ℝ
    (by norm_num)).comp
    (FullChartRobinSmoothLoadDensity.dense_bounded (M := M) e).denseRange_val T.continuous
  apply hd.mono
  rintro _ ⟨f, rfl⟩
  have hf : MemLp (f.val : M → ℝ) 2 ν :=
    MemLp.of_bound f.val.continuous.aestronglyMeasurable ‖f.val‖
      (Eventually.of_forall f.val.norm_coe_le_norm)
  refine ⟨f.val, hf, f.property, ?_⟩
  apply Lp.ext
  exact hf.coeFn_toLp.trans (BoundedContinuousFunction.coeFn_toLp 2 ν ℝ f.val).symm

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M]
  (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- Every smooth approximating boundary field is the actual trace of a
test vector in the existing compact Robin energy completion. -/
theorem dense_boundary : DenseRange (RobinEnergyCompletion.boundary I μ ν) := by
  apply (dense_smooth e ν).mono
  rintro v ⟨ρ, hρ, hρC, rfl⟩
  let u : RobinEnergySeminorm.Test I μ ν :=
    ⟨ρ, hρC.of_le (by simp), HasCompactSupport.of_compactSpace ρ⟩
  refine ⟨(u : RobinEnergyCompletion.Space I μ ν), ?_⟩
  apply Lp.ext
  exact (RobinEnergyCompletion.boundary_coe_ae I μ ν u).trans hρ.coeFn_toLp.symm

/-- Injectivity and density of the same physical Robin response are
derived from trace density. Compactness and H¹ regularity remain separate. -/
theorem response_injective_dense :
    Injective (RobinBoundaryResponse.response I μ ν) ∧
      DenseRange (RobinBoundaryResponse.response I μ ν) :=
  AdjointTraceDomainComparison.response_injective_dense
    (RobinEnergyCompletion.boundary I μ ν) (RobinEnergyCompletion.boundary I μ ν)
    (ContinuousLinearMap.id ℝ (RobinEnergyCompletion.Space I μ ν))
    (dense_boundary e μ ν) (fun _ ↦ rfl)

end SteklovLean.CompactRobinTraceDensity

/-- info: 'SteklovLean.CompactRobinTraceDensity.dense_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactRobinTraceDensity.dense_boundary

/-- info: 'SteklovLean.CompactRobinTraceDensity.response_injective_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactRobinTraceDensity.response_injective_dense
