module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleHarmonicChartMap
public import SteklovLean.LocalHarmonicReadingStrongMaximum

@[expose] public section

/-!
# Strong maximum principle for a compatible harmonic chart reading

This file discharges the coordinate-map hypotheses of
`LocalHarmonicReadingStrongMaximum` for the literal chart composite returned by
`CompatibleHarmonicPhysicalAnalytic.exists_local`.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.CompatibleHarmonicChartStrongMaximum

open ClosableManifold EuclideanWeakHarmonic

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "o" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A global maximum is locally constant when the physical function agrees with the genuine
compatible harmonic chart reading. -/
theorem eventuallyEq_const_of_isMaxOn_chartReading
    (c : M) (e : OpenPartialHomeomorph E (ℝ × ℝ))
    {V : Set P} {r : P → ℝ} {f : M → ℝ} {q : M}
    (hsub : e.source ⊆ chartU I c) (hV : IsOpen V)
    (hVT : V ⊆ fromPair '' e.target)
    (hr : InnerProductSpace.HarmonicOnNhd r V)
    (hS : IsOpen ((extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))))
    (hq : q ∈ (extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V)))
    (heq : EqOn f (r ∘ fun p : M ↦ fromPair (e (extChartAt I c p)))
      ((extChartAt I c).source ∩
        (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))))
    (hmax : IsMaxOn f ((extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))) q) :
    f =ᶠ[𝓝 q] Function.const M (f q) := by
  apply LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMaxOn_reading
    (Complex.isometryOfOrthonormal o) hS hq
    (CompatibleHarmonicChartMap.continuousAt_readingMap I c e V hq)
    heq hV hq.2.2 hr
    (CompatibleHarmonicChartMap.surjectiveOn_readingDomain I c e V hsub hVT)
    hmax

/-- The corresponding local-constancy conclusion at a global minimum. -/
theorem eventuallyEq_const_of_isMinOn_chartReading
    (c : M) (e : OpenPartialHomeomorph E (ℝ × ℝ))
    {V : Set P} {r : P → ℝ} {f : M → ℝ} {q : M}
    (hsub : e.source ⊆ chartU I c) (hV : IsOpen V)
    (hVT : V ⊆ fromPair '' e.target)
    (hr : InnerProductSpace.HarmonicOnNhd r V)
    (hS : IsOpen ((extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))))
    (hq : q ∈ (extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V)))
    (heq : EqOn f (r ∘ fun p : M ↦ fromPair (e (extChartAt I c p)))
      ((extChartAt I c).source ∩
        (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))))
    (hmin : IsMinOn f ((extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))) q) :
    f =ᶠ[𝓝 q] Function.const M (f q) := by
  apply LocalHarmonicReadingStrongMaximum.eventuallyEq_const_of_isMinOn_reading
    (Complex.isometryOfOrthonormal o) hS hq
    (CompatibleHarmonicChartMap.continuousAt_readingMap I c e V hq)
    heq hV hq.2.2 hr
    (CompatibleHarmonicChartMap.surjectiveOn_readingDomain I c e V hsub hVT)
    hmin

end SteklovLean.CompatibleHarmonicChartStrongMaximum

section AxiomCheck

/-- info: 'SteklovLean.CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMaxOn_chartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMaxOn_chartReading

/-- info: 'SteklovLean.CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMinOn_chartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMinOn_chartReading

end AxiomCheck
