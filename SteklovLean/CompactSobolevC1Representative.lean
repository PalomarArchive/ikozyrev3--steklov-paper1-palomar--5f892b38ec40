module

public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.ModelClassicalDerivativeBridge

@[expose] public section

/-! # Real C1 representatives of actual H3 distribution readings in dimension two

Fourier inversion constructs a continuous Frechet derivative, and equality on
all compact smooth tests identifies the representative almost everywhere with
the original real L2 field.
-/

noncomputable section
open TemperedDistribution MeasureTheory FourierTransform Filter Set VectorFourier
open scoped ContDiff SchwartzMap Real Topology BoundedContinuousFunction
namespace SteklovLean.CompactSobolevC1Representative
open CompactWeakSchwartz ModelClassicalDerivativeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- H3 of the actual complexified real L2 field supplies a real C1
representative with genuine scalar almost-everywhere equality. -/
theorem exists_contDiff_ae (hE : Module.finrank ℝ E = 2) {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hs : MemSobolev 3 2 (complexDistribution hf)) :
    ∃ u : E → ℝ, ContDiff ℝ 1 u ∧ f =ᵐ[volume] u := by
  obtain ⟨v, hv, hgrad⟩ := exists_fourierRep (by rw [hE]; norm_num) (by rw [hE]; norm_num) hs
  let vfun : E → ℂ := v
  let G : E →ᵇ ℂ := Real.Lp.fourierTransformInv v
  have hvint : Integrable vfun := L1.integrable_coeFn v
  have hKint : Integrable (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ) := by
    apply (hgrad.const_mul (2 * Real.pi * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).mono'
    · exact (Lp.aestronglyMeasurable v).fourierSMulRight
    · filter_upwards with ξ
      exact (norm_fourierSMulRight_le (innerSL ℝ) vfun ξ).trans (le_of_eq (by ring))
  have hKcont : Continuous (𝓕 (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hKint
  have hGeq : (G : E → ℂ) = fun x ↦ 𝓕 vfun (-x) := by
    change (Real.Lp.fourierTransformInv v : E → ℂ) = _
    rw [Real.Lp.coe_fourierTransformInv]
    funext x
    exact Real.fourierInv_eq_fourier_neg vfun x
  have hG1 : ContDiff ℝ 1 (G : E → ℂ) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨fun x ↦ (𝓕 (fun ξ ↦ fourierSMulRight (innerSL ℝ) vfun ξ) (-x)).comp
      (-ContinuousLinearMap.id ℝ E), ?_, ?_⟩
    · exact (hKcont.comp continuous_neg).clm_comp continuous_const
    · intro x
      rw [hGeq]
      exact (Real.hasFDerivAt_fourier hvint hgrad (-x)).comp x (hasFDerivAt_id x).neg
  have hrep := rep_of_fourier_eq hv
  have he : (fun x ↦ (f x : ℂ)) =ᵐ[volume] (G : E → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((show MemLp (fun x ↦ (f x : ℂ)) 2 volume from hf.ofReal).locallyIntegrable one_le_two)
      G.continuous.locallyIntegrable
    intro η hη hηc
    let φ : 𝓢(E, ℂ) :=
      (hηc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hη)
    have H := hrep φ
    rw [complexDistribution_apply] at H
    change (∫ x, (η x : ℂ) • (f x : ℂ)) = ∫ x, (η x : ℂ) • G x at H
    simpa only [Complex.coe_smul] using H
  exact ⟨fun x ↦ (G x).re, Complex.reCLM.contDiff.comp hG1,
    he.mono fun x hx ↦ by simpa using congrArg Complex.re hx⟩

end SteklovLean.CompactSobolevC1Representative

/-- info: 'SteklovLean.CompactSobolevC1Representative.exists_contDiff_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSobolevC1Representative.exists_contDiff_ae
