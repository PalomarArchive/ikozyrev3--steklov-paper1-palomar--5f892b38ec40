module

public import SteklovLean.FullChartRobinSmoothLoadDensity

@[expose] public section

noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.FullChartRobinC1LoadSubspace
open BoundaryInteriorAtlas FullChartGlobalBoundaryMeasure ImmersionCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Actual boundary L2 classes having a global physical C1 representative.
The representative and its L2 membership are witnessed explicitly. -/
def loads (ν : Measure M) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {v | ∃ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν),
    ContMDiff I 𝓘(ℝ, ℝ) 1 ρ ∧ hρ.toLp ρ = v}
  zero_mem' := by
    refine ⟨0, MemLp.zero, contMDiff_const, ?_⟩
    simp
  add_mem' := by
    rintro v w ⟨ρ, hρ, hρC, rfl⟩ ⟨σ, hσ, hσC, rfl⟩
    exact ⟨ρ + σ, hρ.add hσ, hρC.add hσC, MemLp.toLp_add hρ hσ⟩
  smul_mem' := by
    rintro c v ⟨ρ, hρ, hρC, rfl⟩
    exact ⟨c • ρ, hρ.const_smul c,
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun _ : M ↦ c)).smul hρC,
      MemLp.toLp_const_smul c hρ⟩

/-- Actual global C1 representatives form a dense load submodule for every
finite Borel measure on the surface, including intrinsic boundary length. -/
theorem dense_finite (ν : Measure M) [IsFiniteMeasure ν] :
    Dense (loads e ν : Set (Lp ℝ 2 ν)) := by
  apply (FiniteMeasureSmoothLoadDensity.dense e ν).mono
  rintro v ⟨ρ, hρ, hρC, he⟩
  exact ⟨ρ, hρ, hρC.of_le (by norm_num), he⟩

/-- The physical C1 load submodule is dense for the genuine induced
boundary measure, by the already proved smooth-load density theorem. -/
theorem dense (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (hb : IsCompact ((I).boundary M)) :
    Dense (loads e (boundaryMeasure e C F hb) : Set (Lp ℝ 2 (boundaryMeasure e C F hb))) := by
  apply (FullChartRobinSmoothLoadDensity.dense e C F hb).mono
  rintro v ⟨ρ, hρ, hρC, he⟩
  exact ⟨ρ, hρ, hρC.of_le (by norm_num), he⟩

end SteklovLean.FullChartRobinC1LoadSubspace

/-- info: 'SteklovLean.FullChartRobinC1LoadSubspace.loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinC1LoadSubspace.loads

/-- info: 'SteklovLean.FullChartRobinC1LoadSubspace.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinC1LoadSubspace.dense

/-- info: 'SteklovLean.FullChartRobinC1LoadSubspace.dense_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinC1LoadSubspace.dense_finite
