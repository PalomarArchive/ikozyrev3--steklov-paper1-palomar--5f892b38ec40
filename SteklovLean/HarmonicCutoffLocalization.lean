module

public import SteklovLean.HarmonicCutoffH2
public import SteklovLean.LocalHarmonicDistributionGain

@[expose] public section

/-! # Literal distribution products and vanishing of the outer cutoff source -/

noncomputable section
open TemperedDistribution MeasureTheory Set Filter Function
open scoped ContDiff SchwartzMap LineDeriv Laplacian Topology BigOperators
namespace SteklovLean.HarmonicCutoffLocalization
open CompactWeakSchwartz ModelLocalizationLeibniz WeakHarmonicCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiplication of the genuine distribution reads the literal real product. -/
theorem smul_complexDistribution {ψ f : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hf : MemLp f 2 (volume : Measure E)) (hp : MemLp (fun x ↦ ψ x * f x) 2 volume) :
    smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (complexDistribution hf) = complexDistribution hp := by
  have ht : (fun x ↦ (ψ x : ℂ)).HasTemperateGrowth :=
    (hψc.comp_left (g := Complex.ofReal) rfl).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp hψ)
  ext φ
  simp only [smulLeftCLM_apply_apply, complexDistribution_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    simp only [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- A real L2 source that vanishes on the inner cutoff support has zero
localized first distributional derivatives. -/
theorem smul_lineDeriv_zero {ψ q : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hq : MemLp q 2 (volume : Measure E)) (hz : ∀ x ∈ tsupport ψ, q x = 0) (m : E) :
    smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (∂_{m} (complexDistribution hq)) = 0 := by
  let χ : E → ℂ := fun x ↦ (ψ x : ℂ)
  have hc : HasCompactSupport χ := hψc.comp_left (g := Complex.ofReal) rfl
  have hs : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hψ
  have ht := hc.hasTemperateGrowth hs
  have hdt := hasTemperateGrowth_fderiv_dir hc hs m
  ext φ
  simp only [smulLeftCLM_apply_apply, lineDerivOp_apply_apply, complexDistribution_apply, zero_apply]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport ψ
  · simp only [hz x hx, Complex.ofReal_zero, mul_zero, Pi.zero_apply]
  · have he : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      simp only [χ, image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
    have hx0 : χ x = 0 := he.eq_of_nhds
    have hd0 : fderiv ℝ χ x m = 0 := by rw [he.fderiv_eq]; simp
    change (-(∂_{m} (SchwartzMap.smulLeftCLM ℂ χ φ))) x * (q x : ℂ) = 0
    rw [schwartz_lineDerivOp_smulLeftCLM m hc hs]
    simp only [neg_apply, add_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
      SchwartzMap.smulLeftCLM_apply_apply hdt, hd0, hx0, zero_smul, add_zero, neg_zero, zero_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual outer source vanishes wherever its cutoff equals one locally. -/
theorem source_eq_zero_of_eventually_one {ξ f : E → ℝ} {g : Fin 2 → E → ℝ}
    (v : Fin 2 → E) {x : E} (hξ : ξ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    source ξ f g v x = 0 := by
  have hd (i : Fin 2) : (fun y ↦ fderiv ℝ ξ y (v i)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hξ.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
    simp
  have hd0 (i : Fin 2) : fderiv ℝ ξ x (v i) = 0 := (hd i).eq_of_nhds
  have hdd0 (i : Fin 2) : fderiv ℝ (fun y ↦ fderiv ℝ ξ y (v i)) x (v i) = 0 := by
    rw [(hd i).fderiv_eq]
    simp
  simp only [source, hd0, hdd0, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

end SteklovLean.HarmonicCutoffLocalization

/-- info: 'SteklovLean.HarmonicCutoffLocalization.smul_complexDistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffLocalization.smul_complexDistribution

/-- info: 'SteklovLean.HarmonicCutoffLocalization.smul_lineDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffLocalization.smul_lineDeriv_zero

/-- info: 'SteklovLean.HarmonicCutoffLocalization.source_eq_zero_of_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffLocalization.source_eq_zero_of_eventually_one
