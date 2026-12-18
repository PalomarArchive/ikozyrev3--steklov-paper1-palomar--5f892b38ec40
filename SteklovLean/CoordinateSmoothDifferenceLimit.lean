module

public import SteklovLean.HalfSpaceDifferenceIntegration
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.CoordinateSmoothDifferenceLimit
open HalfSpaceW22Extension

def quotient (φ : CoordinatePlane → ℝ) (v : CoordinatePlane) (h : ℝ) (x : CoordinatePlane) : ℝ :=
  (φ (x+h•v)-φ x)/h

/-- Along any nonzero steps tending to zero, the literal signed difference
of a differentiable function tends to its true directional derivative. -/
theorem pointwise (φ : CoordinatePlane → ℝ) (x v : CoordinatePlane) (hφ : DifferentiableAt ℝ φ x)
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ quotient φ v (s n) x) atTop (𝓝 (fderiv ℝ φ x v)) := by
  have hn : Tendsto s atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall hs⟩
  have he := (hφ.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp hn
  simpa only [quotient, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using he

/-- Smooth compact support yields a genuine global Lipschitz constant. -/
theorem lipschitz (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C : NNReal, LipschitzWith C φ := by
  have hd := hφ.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuousOn hd.continuousOn
  let C : NNReal := ⟨max B 1, by positivity⟩
  refine ⟨C, lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by norm_num)) ?_⟩
  intro x
  change ‖fderiv ℝ φ x‖ ≤ max B 1
  by_cases hx : x ∈ tsupport (fderiv ℝ φ)
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- The difference quotient of a Lipschitz test has a uniform bound for
all signed steps, including zero. -/
theorem quotient_bound {φ : CoordinatePlane → ℝ} {C : NNReal} (hφ : LipschitzWith C φ)
    (x v : CoordinatePlane) (h : ℝ) : ‖quotient φ v h x‖ ≤ C*‖v‖ := by
  by_cases hh : h = 0
  · simp only [quotient, hh, div_zero, norm_zero]
    positivity
  · rw [quotient, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hh)).mpr
    simpa only [add_sub_cancel_left, norm_smul, mul_assoc, mul_comm, mul_left_comm]
      using hφ.norm_sub_le (x+h•v) x

/-- Smooth test differences converge inside pairings with any integrable
local reading. Domination is derived from compact smoothness; neither test
L2 convergence nor a dominating function is imposed as an extra premise. -/
theorem pairing (μ : Measure (CoordinatePlane)) (f φ : CoordinatePlane → ℝ) (hf : Integrable f μ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : CoordinatePlane)
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x*quotient φ v (s n) x ∂μ) atTop
      (𝓝 (∫ x, f x*fderiv ℝ φ x v ∂μ)) := by
  obtain ⟨C, hC⟩ := lipschitz φ hφ hc
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖*((C : ℝ)*‖v‖))
  · intro n
    apply hf.aestronglyMeasurable.mul
    exact (((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous).div_const
      (s n)).aestronglyMeasurable
  · exact hf.norm.mul_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (quotient_bound hC x v (s n)) (norm_nonneg _)
  · apply Eventually.of_forall
    intro x
    exact (pointwise φ x v (hφ.differentiable (by norm_num) x) s hs ht).const_mul (f x)

end SteklovLean.CoordinateSmoothDifferenceLimit

/-- info: 'SteklovLean.CoordinateSmoothDifferenceLimit.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSmoothDifferenceLimit.pointwise

/-- info: 'SteklovLean.CoordinateSmoothDifferenceLimit.lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSmoothDifferenceLimit.lipschitz

/-- info: 'SteklovLean.CoordinateSmoothDifferenceLimit.quotient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSmoothDifferenceLimit.quotient_bound

/-- info: 'SteklovLean.CoordinateSmoothDifferenceLimit.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSmoothDifferenceLimit.pairing
