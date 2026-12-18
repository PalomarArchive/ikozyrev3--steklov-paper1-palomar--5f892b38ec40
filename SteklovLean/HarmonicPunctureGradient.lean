module

public import SteklovLean.HarmonicPlaneRegularity
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! # Extending the genuine complex gradient of a harmonic remainder

The input is actual harmonicity and a bound for the real Fréchet derivative.
The complex gradient is then holomorphic off the puncture and has a proved
holomorphic extension to the whole disk. No extension is an input.
-/
noncomputable section
open Set Filter InnerProductSpace Metric
open scoped Topology ContDiff Laplacian
namespace SteklovLean.HarmonicPunctureGradient

/-- A literal O(norm z) remainder has the zero continuous extension at the puncture. -/
theorem continuousAt_update_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {R B : ℝ} (hR : 0 < R)
    (hb : ∀ z ∈ ball 0 R \ {0}, ‖f z‖ ≤ B * ‖z‖) :
    ContinuousAt (Function.update f 0 0) 0 := by
  apply continuousAt_update_same.mpr
  have hn : Tendsto (fun z : ℂ ↦ B * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Pi.mul_def, norm_zero, mul_zero] using
      ((continuous_const.mul continuous_norm).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' ?_ hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR), self_mem_nhdsWithin] with z hz hz0
  exact hb z ⟨hz, hz0⟩

/-- A scalar harmonic function remains harmonic after analytic substitution. -/
theorem harmonicAt_comp_analytic {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (f ∘ g) z := by
  refine ⟨hf.1.comp z (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  filter_upwards [hg.eventually_analyticAt,
    hg.continuousAt.preimage_mem_nhds hf.eventually] with y hy hfy
  change HarmonicAt f (g y) at hfy
  rw [LaplacianComposition.laplacian_analytic hfy.1 hy, hfy.2.self_of_nhds]
  simp

/-- A bound for the actual real differential bounds the literal complex gradient. -/
theorem norm_complex_gradient_le (f : ℂ → ℝ) (z : ℂ) :
    ‖(fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ)‖ ≤
      2 * ‖fderiv ℝ f z‖ := by
  calc
    _ ≤ ‖(fderiv ℝ f z 1 : ℂ)‖ + ‖Complex.I * (fderiv ℝ f z Complex.I : ℂ)‖ := norm_sub_le _ _
    _ = ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z Complex.I‖ := by simp
    _ ≤ ‖fderiv ℝ f z‖ * ‖(1 : ℂ)‖ + ‖fderiv ℝ f z‖ * ‖Complex.I‖ :=
      add_le_add ((fderiv ℝ f z).le_opNorm _) ((fderiv ℝ f z).le_opNorm _)
    _ = _ := by simp; ring

/-- The genuine complex gradient of a harmonic function with bounded real
differential on a punctured disk extends holomorphically to the entire disk. -/
theorem exists_gradient_extension {f : ℂ → ℝ} {R B : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, ‖fderiv ℝ f z‖ ≤ B) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧
      ∀ z ∈ ball 0 R \ {0},
        g z = (fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ) := by
  let q := fun z ↦ (fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ)
  have hd : DifferentiableOn ℂ q (ball 0 R \ {0}) :=
    fun z hz ↦ (_root_.HarmonicAt.differentiableAt_complex_partial (hf z hz)).differentiableWithinAt
  have hbound : BddAbove (norm ∘ q '' (ball 0 R \ {0})) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_complex_gradient_le f z).trans (mul_le_mul_of_nonneg_left (hb z hz) (by norm_num))
  have hg := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hR) hd hbound
  refine ⟨_, hg.analyticOnNhd isOpen_ball, ?_⟩
  intro z hz
  exact Function.update_of_ne hz.2 _ _

end SteklovLean.HarmonicPunctureGradient

/-- info: 'SteklovLean.HarmonicPunctureGradient.continuousAt_update_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPunctureGradient.continuousAt_update_zero

/-- info: 'SteklovLean.HarmonicPunctureGradient.harmonicAt_comp_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPunctureGradient.harmonicAt_comp_analytic

/-- info: 'SteklovLean.HarmonicPunctureGradient.norm_complex_gradient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPunctureGradient.norm_complex_gradient_le

/-- info: 'SteklovLean.HarmonicPunctureGradient.exists_gradient_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPunctureGradient.exists_gradient_extension
