module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleHarmonicPhysicalAnalytic

@[expose] public section

/-!
# The concrete coordinate map of a compatible harmonic reading

This file records the elementary chart facts needed by the local strong maximum principle.  They
are proved for the literal composite used by `CompatibleHarmonicPhysicalAnalytic.exists_local`,
without adding continuity or local-surjectivity assumptions to downstream geometric theorems.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.CompatibleHarmonicChartMap

open ClosableManifold EuclideanWeakHarmonic

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The literal coordinate map in a compatible harmonic reading is continuous at every point of
its physical chart domain. -/
theorem continuousAt_readingMap
    (c : M) (e : OpenPartialHomeomorph E (ℝ × ℝ)) (V : Set P) {q : M}
    (hq : q ∈ (extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))) :
    ContinuousAt (fun p : M ↦ fromPair (e (extChartAt I c p))) q := by
  have hext := continuousAt_extChartAt' hq.1
  have he := (e.continuousAt hq.2.1).comp hext
  simpa only [Function.comp_def] using fromPair.continuous.continuousAt.comp he

/-- Every point of the planar reading domain has a preimage in the literal physical chart domain.
The preimage is obtained by the two genuine partial-homeomorphism inverses. -/
theorem surjectiveOn_readingDomain
    (c : M) (e : OpenPartialHomeomorph E (ℝ × ℝ)) (V : Set P)
    (hsub : e.source ⊆ chartU I c) (hVT : V ⊆ fromPair '' e.target) :
    ∀ z ∈ V, ∃ p ∈ (extChartAt I c).source ∩
        (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V)),
      fromPair (e (extChartAt I c p)) = z := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hVT hz
  let w : E := e.symm y
  have hw : w ∈ e.source := e.map_target hy
  have hwt : w ∈ (extChartAt I c).target := (hsub hw).1
  let p : M := (extChartAt I c).symm w
  have hp_source : p ∈ (extChartAt I c).source := (extChartAt I c).map_target hwt
  have hew : e w = y := e.right_inv hy
  have hchart : extChartAt I c p = w := (extChartAt I c).right_inv hwt
  refine ⟨p, ⟨hp_source, ?_⟩, ?_⟩
  · change extChartAt I c p ∈ e.source ∩ e ⁻¹' (fromPair ⁻¹' V)
    rw [hchart]
    exact ⟨hw, by change fromPair (e w) ∈ V; rw [hew, hyz]; exact hz⟩
  · rw [hchart, hew, hyz]

end SteklovLean.CompatibleHarmonicChartMap

section AxiomCheck

/-- info: 'SteklovLean.CompatibleHarmonicChartMap.continuousAt_readingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicChartMap.continuousAt_readingMap

/-- info: 'SteklovLean.CompatibleHarmonicChartMap.surjectiveOn_readingDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicChartMap.surjectiveOn_readingDomain

end AxiomCheck
