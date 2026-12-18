module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.LocalPhysicalL2Assembly

/-- Local L2 neighbourhoods of a nonnegative scalar give measurable readings
on the entire region and L2 on every compact subset, without infinite-cover summability. -/
theorem on_compacts {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] (μ : Measure X) (S : Set X) (f : X → ℝ)
    (hn : ∀ x, 0 ≤ f x)
    (hlocal : ∀ x ∈ S, ∃ K : Set X, IsCompact K ∧ K ⊆ S ∧
      (∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ K) ∧ MemLp f 2 (μ.restrict K)) :
    LocallyIntegrableOn (fun x ↦ (f x)^2) S μ ∧
      AEStronglyMeasurable f (μ.restrict S) ∧
      ∀ K : Set X, IsCompact K → K ⊆ S → MemLp f 2 (μ.restrict K) := by
  have hs : LocallyIntegrableOn (fun x ↦ (f x)^2) S μ := by
    intro x hx
    obtain ⟨K, hK, hKS, ⟨V, hV, hxV, hVK⟩, hf⟩ := hlocal x hx
    exact ⟨K, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV.mem_nhds hxV) hVK), hf.integrable_sq⟩
  have hm : AEStronglyMeasurable f (μ.restrict S) := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable).congr
    exact Filter.Eventually.of_forall (fun x ↦ Real.sqrt_sq (hn x))
  refine ⟨hs, hm, ?_⟩
  intro K hK hKS
  have hmk := hm.mono_measure (Measure.restrict_mono_set μ hKS)
  exact (memLp_two_iff_integrable_sq hmk).mpr (hs.integrableOn_compact_subset hKS hK)

end SteklovLean.LocalPhysicalL2Assembly

/-- info: 'SteklovLean.LocalPhysicalL2Assembly.on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPhysicalL2Assembly.on_compacts
