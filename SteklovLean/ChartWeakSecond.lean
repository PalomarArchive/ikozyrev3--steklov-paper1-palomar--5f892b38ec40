module

public import SteklovLean.ChartSecondBridge

@[expose] public section

/-!
# Chart-local weak second derivatives

This file packages the Euclidean weak-second-directional-derivative predicate for a single
compactly supported chart reading.  It is an interface for a future local `W^(2,2)` construction,
not that construction: it contains neither the `L²` requirements nor a gluing theorem between
charts.
-/

open MeasureTheory Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartWeakSecond

open SteklovLean SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- All Euclidean weak second directional derivatives of the extension-by-zero chart reading.
The derivative functions are explicit witnesses: they are not hard-wired to Lean's `fderiv`,
which need not represent a weak derivative for a nonsmooth function.  The compact chart support
is carried separately by the hypotheses of witness theorems. -/
def HasWeakSecondDerivativesInChart (mu : Measure E) (x0 : M) (h : M → ℝ) : Prop :=
  ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
    ∀ v w : E,
      HasWeakSecondLineDerivAt mu (chartRep I x0 h) (derivOne v) (derivTwo v w) v w

/-- Compactly chart-supported smooth `C²` functions inhabit the chart-local weak-second predicate. -/
theorem hasWeakSecondDerivativesInChart_of_contMDiff
    (mu : Measure E) [mu.IsAddHaarMeasure] (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0) :
    HasWeakSecondDerivativesInChart I mu x0 h := by
  refine ⟨(fun v y ↦ fderiv ℝ (chartRep I x0 h) y v),
    (fun v w y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w), ?_⟩
  intro v w
  exact ChartSecondBridge.hasWeakSecondLineDerivAt_chartRep I mu x0 hK hKsub hh hsupp v w

end SteklovLean.ChartWeakSecond

section AxiomCheck

/-- info: 'SteklovLean.ChartWeakSecond.HasWeakSecondDerivativesInChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartWeakSecond.HasWeakSecondDerivativesInChart

/-- info: 'SteklovLean.ChartWeakSecond.hasWeakSecondDerivativesInChart_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartWeakSecond.hasWeakSecondDerivativesInChart_of_contMDiff

end AxiomCheck
