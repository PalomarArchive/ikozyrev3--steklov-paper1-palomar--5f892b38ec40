module

public import SteklovLean.LocalContGradNorm
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! Pointwise vanishing of a C1 differential from its almost-everywhere vanishing. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.LocalZeroDifferential
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure M) [μ.IsOpenPosMeasure]

/-- Positivity on open sets and local C1 regularity upgrade ae-zero to pointwise
zero on the same open set; no boundary regularity is added. -/
theorem eq_zero_on {s : Set M} (hs : IsOpen s) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f s)
    (hae : ∀ᵐ p ∂μ, p ∈ s → mvfderiv I f p = 0) :
    ∀ p ∈ s, mvfderiv I f p = 0 := by
  have hn : (fun p ↦ ‖mvfderiv I f p‖) =ᵐ[μ.restrict s] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hs.measurableSet] with p hp hps
    rw [hp hps]
    exact ContinuousLinearMap.opNorm_zero
  have hc : ContinuousOn (fun p ↦ ‖mvfderiv I f p‖) s :=
    LocalContGradNorm.continuousOn_dfNorm I hs hf
  have hz := Measure.eqOn_open_of_ae_eq hn hs hc continuousOn_const
  intro p hp
  exact (norm_eq_zero (a := mvfderiv I f p)).mp (hz hp)

end SteklovLean.LocalZeroDifferential

/-- info: 'SteklovLean.LocalZeroDifferential.eq_zero_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalZeroDifferential.eq_zero_on
