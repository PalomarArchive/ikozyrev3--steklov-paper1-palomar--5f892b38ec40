module

public import SteklovLean.SobolevFourierMoments
public import SteklovLean.CompactWeakSchwartz

@[expose] public section

/-! # Classical representatives of arbitrary finite Sobolev order in dimension two

Polynomial Fourier moments give genuine Frechet smoothness by differentiating
the actual Fourier integral. Compact tests identify the real representative.
-/
noncomputable section
open TemperedDistribution MeasureTheory FourierTransform Filter Set VectorFourier
open scoped ContDiff SchwartzMap Real Topology BoundedContinuousFunction
namespace SteklovLean.SobolevSmoothRepresentative
open CompactWeakSchwartz ModelClassicalDerivativeBridge SobolevFourierMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_lower_moment {v : E → ℂ} (hv : Integrable v) {N k : ℕ}
    (hN : Integrable (fun x ↦ ‖x‖ ^ N * ‖v x‖)) (hk : k ≤ N) :
    Integrable (fun x ↦ ‖x‖ ^ k * ‖v x‖) := by
  apply (hv.norm.add hN).mono'
  · exact (continuous_norm.pow k).aestronglyMeasurable.mul hv.aestronglyMeasurable.norm
  · filter_upwards with x
    have hpow : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ N := by
      by_cases h : ‖x‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg x) h).trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) N))
      · exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (v x))]

/-- Order n+2 in dimension two yields a true real C^n representative of the
original real L2 scalar, with the actual almost-everywhere identification. -/
theorem exists_contDiff_ae (n : ℕ) (hE : Module.finrank ℝ E = 2) {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hs : MemSobolev ((n : ℝ) + 2) 2 (complexDistribution hf)) :
    ∃ u : E → ℝ, ContDiff ℝ n u ∧ f =ᵐ[volume] u := by
  obtain ⟨v, hv, hmoment⟩ := exists_fourierRep_moment n (by rw [hE]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (by rw [hE]; push_cast; linarith) hs
  let vfun : E → ℂ := v
  let G : E →ᵇ ℂ := Real.Lp.fourierTransformInv v
  have hvint : Integrable vfun := L1.integrable_coeFn v
  have hGn : ContDiff ℝ n (G : E → ℂ) := by
    have hF : ContDiff ℝ n (𝓕 vfun) := Real.contDiff_fourier (N := (n : ℕ∞))
      (fun k hk ↦ integrable_lower_moment hvint hmoment (by exact_mod_cast hk))
    have hGeq : (G : E → ℂ) = fun x ↦ 𝓕 vfun (-x) := by
      change (Real.Lp.fourierTransformInv v : E → ℂ) = _
      rw [Real.Lp.coe_fourierTransformInv]
      funext x
      exact Real.fourierInv_eq_fourier_neg vfun x
    rw [hGeq]
    exact hF.comp contDiff_neg
  have hrep := rep_of_fourier_eq hv
  have he : (fun x ↦ (f x : ℂ)) =ᵐ[volume] (G : E → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((show MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure E) from hf.ofReal).locallyIntegrable one_le_two)
      G.continuous.locallyIntegrable
    intro η hη hηc
    let φ : 𝓢(E, ℂ) :=
      (hηc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hη)
    have H := hrep φ
    rw [complexDistribution_apply] at H
    change (∫ x, (η x : ℂ) • (f x : ℂ)) = ∫ x, (η x : ℂ) • G x at H
    simpa only [Complex.coe_smul] using H
  exact ⟨fun x ↦ (G x).re, Complex.reCLM.contDiff.comp hGn,
    he.mono fun x hx ↦ by simpa using congrArg Complex.re hx⟩

end SteklovLean.SobolevSmoothRepresentative

/-- info: 'SteklovLean.SobolevSmoothRepresentative.exists_contDiff_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SobolevSmoothRepresentative.exists_contDiff_ae
