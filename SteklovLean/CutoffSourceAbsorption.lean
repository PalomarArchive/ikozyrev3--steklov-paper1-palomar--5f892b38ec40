module

public import SteklovLean.PlaneDifferenceSourceBound
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.CutoffSourceAbsorption

/-- The full derivative of a squared cutoff has an absorbable principal
part. The derivative bound is squared, so no sign of the cutoff is needed. -/
theorem square_bound (η d ξ s D : ℝ) (hη : η^2 ≤ 1) (hd : d^2 ≤ D) :
    (η^2*ξ+2*η*d*s)^2 ≤ 2*η^2*ξ^2+8*D*s^2 := by
  have h1 := mul_le_mul_of_nonneg_right hη (sq_nonneg (η*ξ))
  have h2 := mul_le_mul_of_nonneg_right hη (sq_nonneg (d*s))
  have h3 := mul_le_mul_of_nonneg_right hd (sq_nonneg s)
  nlinarith [sq_nonneg (η^2*ξ-2*η*d*s)]

/-- Integrating the squared-cutoff derivative is justified by local L2
and compact continuous multipliers, before applying the pointwise bound. -/
theorem integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {K : Set E} (hK : IsCompact K) (η d ξ s : E → ℝ)
    (hη : ContinuousOn η K) (hd : ContinuousOn d K)
    (hξ : MemLp ξ 2 (μ.restrict K)) (hs : MemLp s 2 (μ.restrict K))
    (D : ℝ) (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, d x^2 ≤ D) :
    IntegrableOn (fun x ↦ (η x^2*ξ x+2*η x*d x*s x)^2) K μ ∧
    (∫ x in K, (η x^2*ξ x+2*η x*d x*s x)^2 ∂μ) ≤
      2*(∫ x in K, η x^2*ξ x^2 ∂μ)+8*D*(∫ x in K, s x^2 ∂μ) := by
  have hm {f c : E → ℝ} (hf : MemLp f 2 (μ.restrict K)) (hc : ContinuousOn c K) :=
    WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hf hK hc
  have hJ : MemLp (fun x ↦ η x^2*ξ x+2*η x*d x*s x) 2 (μ.restrict K) :=
    (hm hξ (hη.pow 2)).add (hm hs ((continuousOn_const.mul hη).mul hd))
  have hP : Integrable (fun x ↦ η x^2*ξ x^2) (μ.restrict K) := by
    apply (hm hξ hη).integrable_sq.congr
    filter_upwards [] with x
    ring
  have h1 : Integrable (fun x ↦ 2*(η x^2*ξ x^2)) (μ.restrict K) := hP.const_mul 2
  have h2 : Integrable (fun x ↦ 8*D*s x^2) (μ.restrict K) := hs.integrable_sq.const_mul _
  have hsum : Integrable (fun x ↦ 2*(η x^2*ξ x^2)+8*D*s x^2) (μ.restrict K) := h1.add h2
  have hi := integral_mono_ae hJ.integrable_sq hsum
    (ae_restrict_of_forall_mem hK.measurableSet (fun x hx ↦ by
      simpa only [mul_assoc] using square_bound (η x) (d x) (ξ x) (s x) D (hr x hx) (hD x hx)))
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hi
  exact ⟨hJ.integrable_sq, hi⟩

/-- The cutoff term used in the actual energy test is exactly the
squared-cutoff Leibniz expression, for the ordinary Frechet derivative. -/
theorem derivative_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E → ℝ) (hη : Differentiable ℝ η) (x v : E) :
    fderiv ℝ (fun z ↦ η z^2) x v = 2*η x*fderiv ℝ η x v := by
  have he : (fun z ↦ η z^2) = η*η := by funext z; simp [pow_two]
  rw [he, fderiv_mul (hη x) (hη x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The integral bound applies to the literal derivative of the squared
cutoff, without postulating its Leibniz formula. -/
theorem derivative_integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {K : Set E} (hK : IsCompact K) (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (v : E) (ξ s : E → ℝ) (hξ : MemLp ξ 2 (μ.restrict K))
    (hs : MemLp s 2 (μ.restrict K)) (D : ℝ)
    (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x v)^2 ≤ D) :
    IntegrableOn (fun x ↦ (η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x)^2) K μ ∧
    (∫ x in K, (η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x)^2 ∂μ) ≤
      2*(∫ x in K, η x^2*ξ x^2 ∂μ)+8*D*(∫ x in K, s x^2 ∂μ) := by
  simp_rw [derivative_square η (hη.differentiable (by norm_num))]
  exact integral_bound μ hK η (fun x ↦ fderiv ℝ η x v) ξ s hη.continuous.continuousOn
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn hξ hs D hr hD

/-- Choosing epsilon=kappa/8 absorbs the derivative part of the load.
This scalar lemma combines separately established energy and source bounds;
it does not assert that a weak solution satisfies either input. -/
theorem absorb (κ E J S R T L D : ℝ) (hκ : 0 < κ)
    (henergy : κ^2*E ≤ 2*κ*|L|+T)
    (hsource : |L| ≤ (κ/8)*J+(4*(κ/8))⁻¹*R)
    (hJ : J ≤ 2*E+8*D*S) :
    κ^2/2*E ≤ T+2*κ^2*D*S+4*R := by
  have hi : (4*(κ/8))*(4*(κ/8))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hir := congrArg (fun t : ℝ ↦ t*R) hi
  have hs := mul_le_mul_of_nonneg_left hsource (show 0 ≤ 2*κ by positivity)
  have hj := mul_le_mul_of_nonneg_left hJ (show 0 ≤ κ^2/4 by positivity)
  nlinarith

end SteklovLean.CutoffSourceAbsorption

/-- info: 'SteklovLean.CutoffSourceAbsorption.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffSourceAbsorption.square_bound

/-- info: 'SteklovLean.CutoffSourceAbsorption.integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffSourceAbsorption.integral_bound

/-- info: 'SteklovLean.CutoffSourceAbsorption.derivative_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffSourceAbsorption.derivative_square

/-- info: 'SteklovLean.CutoffSourceAbsorption.derivative_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffSourceAbsorption.derivative_integral_bound

/-- info: 'SteklovLean.CutoffSourceAbsorption.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffSourceAbsorption.absorb
