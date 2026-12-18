module

public import SteklovLean.HarmonicCutoffLocalization

@[expose] public section

/-! # H3 of actual compact localizations of the original harmonic first graph

A genuine outer cutoff is one near the prescribed inner support. Its explicit
L2 Laplacian source vanishes there. The proved distribution localization and
elliptic gain then yield H3 of the original inner product itself.
-/

noncomputable section
open TemperedDistribution MeasureTheory Set Filter Function
open scoped ContDiff SchwartzMap LineDeriv Laplacian Topology BigOperators
namespace SteklovLean.HarmonicCutoffH3
open WeakDeriv CompactWeakSchwartz HarmonicCutoffLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every actual compact localization of the local weak harmonic graph is H3.
The displayed L2 reading can be the one already supplied by cutoff_h2. -/
theorem cutoff_h3 (b : OrthonormalBasis (Fin 2) ℝ E)
    {ψ f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hf : MemLp (fun x ↦ ψ x * f x) 2 (volume : Measure E)) :
    MemSobolev 3 2 (complexDistribution hf) := by
  obtain ⟨ξ, hξ, hξc, hξU, hξone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open hψc hU hψU
  obtain ⟨hF, _, hQ, _, hΔ, h2⟩ := HarmonicCutoffH2.cutoff_h2 b hU H hh hξ hξc hξU
  have hzero (m : E) : smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ))
      (∂_{m} (Δ (complexDistribution hF))) = 0 := by
    rw [hΔ]
    apply smul_lineDeriv_zero hψ hψc hQ _ m
    intro x hx
    exact source_eq_zero_of_eventually_one b
      (eventually_nhdsSet_iff_forall.mp hξone x hx)
  have h3 := LocalHarmonicDistributionGain.localized_h3
    (hψc.comp_left (g := Complex.ofReal) rfl) (Complex.ofRealCLM.contDiff.comp hψ) h2 hzero
  have heq : (fun x ↦ ψ x * (ξ x * f x)) = (fun x ↦ ψ x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hξone.self_of_nhdsSet x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hp : MemLp (fun x ↦ ψ x * (ξ x * f x)) 2 volume := by rwa [heq]
  change MemSobolev 3 2 (smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) (complexDistribution hF)) at h3
  rw [smul_complexDistribution hψ hψc hF hp] at h3
  have hd : complexDistribution hp = complexDistribution hf := by
    ext φ
    simp only [complexDistribution_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ congrArg (fun r : ℝ ↦ φ x * (r : ℂ)) (congrFun heq x)
  rwa [hd] at h3

end SteklovLean.HarmonicCutoffH3

/-- info: 'SteklovLean.HarmonicCutoffH3.cutoff_h3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffH3.cutoff_h3
