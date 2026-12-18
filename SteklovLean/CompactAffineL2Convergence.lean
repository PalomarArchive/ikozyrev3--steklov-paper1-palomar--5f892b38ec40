module

public import SteklovLean.FullChartWeakLocalization
public import SteklovLean.RestrictedL2ZeroExtension
public import SteklovLean.AffineHaarWeakTransport

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace SteklovLean.CompactAffineL2Convergence
open FullChartWeakLocalization RestrictedL2ZeroExtension AffineHaarWeakTransport
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (a : F) {K : Set E} (hK : IsCompact K)
  (ψ : E → ℝ) (hψ : Continuous ψ)

/-- Multiply on the compact buffer, extend by zero and use the actual affine
Haar coordinate transport. No global L2 input is required. -/
def reading : Lp ℝ 2 (μ.restrict K) →L[ℝ] Lp ℝ 2 ν :=
  (transportL2 μ ν L a).comp
    ((zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp (compactMultiplier μ hK ψ hψ))

/-- The constructed operator has the literal cutoff and inverse-affine reading. -/
theorem reading_ae (u : Lp ℝ 2 (μ.restrict K)) {f : E → ℝ}
    (hu : (u : E → ℝ) =ᵐ[μ.restrict K] f) :
    (reading μ ν L a hK ψ hψ u : F → ℝ) =ᵐ[ν]
      (K.indicator (fun x ↦ ψ x * f x)) ∘ (affine L a).symm :=
  transportL2_coe_ae μ ν L a _ (zeroExtension_coe_ae μ hK.measurableSet _
    (compactMultiplier_coe_ae μ hK ψ hψ u hu))

include hK hψ in
/-- Compact-local L2 convergence survives cutoff, zero extension and the true
affine change of Haar measure, with finite L2 output representatives. -/
theorem tendsto {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)) :
    MemLp ((K.indicator (fun x ↦ ψ x * g x)) ∘ (affine L a).symm) 2 ν ∧
    (∀ n, MemLp ((K.indicator (fun x ↦ ψ x * f n x)) ∘ (affine L a).symm) 2 ν) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦
      K.indicator (fun x ↦ ψ x * f n x) ((affine L a).symm y) -
      K.indicator (fun x ↦ ψ x * g x) ((affine L a).symm y)) 2 ν).toReal) atTop (𝓝 0) := by
  let T := reading μ ν L a hK ψ hψ
  have hLp : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply ht.congr
    intro n
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change f n x - g x = ((hf n).toLp (f n) : E → ℝ) x - (hg.toLp g : E → ℝ) x
    rw [hx, hy]
  have hn := fun n ↦ reading_ae μ ν L a hK ψ hψ _ (hf n).coeFn_toLp
  have h0 := reading_ae μ ν L a hK ψ hψ _ hg.coeFn_toLp
  refine ⟨(Lp.memLp (T (hg.toLp g))).ae_eq h0,
    fun n ↦ (Lp.memLp (T ((hf n).toLp (f n)))).ae_eq (hn n), ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.mp ((T.continuous.tendsto (hg.toLp g)).comp hLp)
  apply h.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [hn n, h0] with y hy hz
  change (T ((hf n).toLp (f n)) : F → ℝ) y - (T (hg.toLp g) : F → ℝ) y = _
  exact congrArg₂ (fun a b : ℝ ↦ a - b) hy hz

include hK hψ in
/-- On a target region whose nonzero cutoff lies over the buffer, the indicator
can be removed. Thus the actual localized functions converge in restricted L2. -/
theorem raw_on {S : Set F} (hS : MeasurableSet S)
    (hsupport : ∀ y ∈ S, ψ ((affine L a).symm y) ≠ 0 → (affine L a).symm y ∈ K)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)) :
    MemLp (fun y ↦ ψ ((affine L a).symm y) * g ((affine L a).symm y)) 2 (ν.restrict S) ∧
    (∀ n, MemLp (fun y ↦ ψ ((affine L a).symm y) * f n ((affine L a).symm y)) 2 (ν.restrict S)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦
      ψ ((affine L a).symm y) * f n ((affine L a).symm y) -
      ψ ((affine L a).symm y) * g ((affine L a).symm y)) 2 (ν.restrict S)).toReal) atTop (𝓝 0) := by
  let P (v : E → ℝ) : F → ℝ := (K.indicator (fun x ↦ ψ x * v x)) ∘ (affine L a).symm
  obtain ⟨hgP, hfP, htP⟩ := tendsto μ ν L a hK ψ hψ hf hg ht
  have he (v : E → ℝ) : P v =ᵐ[ν.restrict S]
      fun y ↦ ψ ((affine L a).symm y) * v ((affine L a).symm y) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    change K.indicator (fun x ↦ ψ x * v x) ((affine L a).symm y) = _
    by_cases hk : (affine L a).symm y ∈ K
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk]
      have hz : ψ ((affine L a).symm y) = 0 := by
        by_contra hn
        exact hk (hsupport y hy hn)
      rw [hz, zero_mul]
  have htr : Tendsto (fun n ↦ (eLpNorm (fun y ↦ P (f n) y - P g y) 2 (ν.restrict S)).toReal)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ htP
    intro n
    exact ENNReal.toReal_mono ((hfP n).sub hgP).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  refine ⟨(hgP.restrict S).ae_eq (he g), fun n ↦ ((hfP n).restrict S).ae_eq (he (f n)), ?_⟩
  apply htr.congr
  intro n
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae ((he (f n)).sub (he g))

end SteklovLean.CompactAffineL2Convergence

/-- info: 'SteklovLean.CompactAffineL2Convergence.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactAffineL2Convergence.reading

/-- info: 'SteklovLean.CompactAffineL2Convergence.reading_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactAffineL2Convergence.reading_ae

/-- info: 'SteklovLean.CompactAffineL2Convergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactAffineL2Convergence.tendsto

/-- info: 'SteklovLean.CompactAffineL2Convergence.raw_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactAffineL2Convergence.raw_on
