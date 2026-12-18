module

public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.WeakW12Classical
public import SteklovLean.Cutoff

@[expose] public section

/-! # Actual weak manifold multiplication by smooth scalar functions

The first-order Leibniz identity is proved in every physical chart. Local
smoothness of the coordinate multiplier suffices, so no global smooth
extension of a chart representative or second weak derivative is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Multiplier
open WeakFirstChartSemantics WeakW12Classical ClosableManifold
open InvariantFieldChartLimits WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- A manifold smooth function has a smooth coordinate representative on
its actual open chart domain, regardless of its extension across the chart edge. -/
theorem contDiffOn_chartRep {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (c : M) :
    ContDiffOn ℝ ∞ (chartRep I c χ) (chartU I c) := by
  have hi : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (chartU I c) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).mono (chartU_subset_target I c)
  intro z hz
  have hc := hχ.contMDiffAt.comp z (hi.contMDiffAt ((isOpen_chartU I c).mem_nhds hz))
  exact (hc.contDiffAt.congr_of_eventuallyEq (chartRep_eventuallyEq I c χ hz)).contDiffWithinAt

/-- The product has exactly χG + f dχ as its actual weak covector, in every
physical chart. Neither global weighted integrability nor second derivatives
are required for this first-order local identity. -/
theorem mul_contMDiff {f χ : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    HasWeakDifferential I μ b (fun p ↦ χ p * f p)
      (fun p ↦ χ p • G p + f p • mvfderiv I χ p) := by
  intro c i
  apply (WeakLocalMultiplier.mul_contDiffOn (hf c i) (isOpen_chartU I c)
    (contDiffOn_chartRep I hχ c)).congr_on
  · intro z hz
    rw [chartRep_eq_of_mem I c χ hz, chartRep_eq_of_mem I c f hz,
      chartRep_eq_of_mem I c (fun p ↦ χ p * f p) hz]
  · intro z hz
    rw [chartRep_eq_of_mem I c χ hz, chartRep_eq_of_mem I c f hz,
      classical_chart_reading I b (hχ.mdifferentiable (by simp)) c i hz]
    simp only [gradientFieldChartReading, add_apply, smul_apply, smul_eq_mul]

end SteklovLean.WeakW12Multiplier

/-- info: 'SteklovLean.WeakW12Multiplier.contDiffOn_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Multiplier.contDiffOn_chartRep

/-- info: 'SteklovLean.WeakW12Multiplier.mul_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Multiplier.mul_contMDiff
