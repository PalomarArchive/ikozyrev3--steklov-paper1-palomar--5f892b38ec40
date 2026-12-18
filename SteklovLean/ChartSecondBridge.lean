module

public import SteklovLean.ChartBridge

@[expose] public section

/-!
# Smooth second weak derivatives through a chart

This module connects compactly supported `C^2` manifold functions to the Euclidean weak
second-directional-derivative predicate used by the future local `H^2` construction. It is only
a smooth chart bridge: no weak chart transport for nonsmooth functions, weighted norm comparison,
or manifold `W^(2,2)` carrier is asserted.
-/

open MeasureTheory Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartSecondBridge

open SteklovLean SteklovLean.ChartBridge SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- A compactly chart-supported `C^2` manifold function has the expected two Euclidean weak
directional derivatives after reading it in the chart. The conclusion is global on the model
space because the chart reading is the proved smooth extension by zero. -/
theorem hasWeakSecondLineDerivAt_chartRep
    (mu : Measure E) [mu.IsAddHaarMeasure] (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (v w : E) :
    HasWeakSecondLineDerivAt mu (chartRep I x0 h)
      (fun y ↦ fderiv ℝ (chartRep I x0 h) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) v w := by
  apply hasWeakSecondLineDerivAt_of_contDiff (μ := mu) v w
  exact contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp

end SteklovLean.ChartSecondBridge

section AxiomCheck

/-- info: 'SteklovLean.ChartSecondBridge.hasWeakSecondLineDerivAt_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartSecondBridge.hasWeakSecondLineDerivAt_chartRep

end AxiomCheck
