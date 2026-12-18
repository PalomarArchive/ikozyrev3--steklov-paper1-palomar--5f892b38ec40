module

public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.Elliptic
public import SteklovLean.ModelSobolevEmbedding

@[expose] public section

/-!
# A continuous representative from a compact weak second-order jet

The genuine weak second derivatives supply the distributional Laplacian.
The H2 embedding then gives scalar a.e. equality to an actual real continuous
function. Harmonicity and classical differentiability are not premises.
-/

noncomputable section

open MeasureTheory Set Filter Function TemperedDistribution
open scoped ContDiff Topology SchwartzMap LineDeriv Laplacian ENNReal

namespace SteklovLean.CompactWeakH2Continuous

open WeakDeriv CompactWeakSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The true weak second derivatives yield H2 membership in two dimensions. -/
theorem memSobolev_two (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g h : Fin 2 → E → ℝ} {K : Set E}
    (hf : MemLp f 2 (volume : Measure E)) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i, MemLp (h i) 2 volume) (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K → f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i, h i x = 0)
    (hw : ∀ i, HasWeakSecondLineDerivAt volume f (g i) (h i) (b i) (b i)) :
    MemSobolev 2 2 (complexDistribution hf) := by
  have hd (i : Fin 2) : ∂_{b i} (∂_{b i} (complexDistribution hf)) =
      complexDistribution (hh i) := by
    rw [lineDeriv_complexDistribution hf (hg i) hK
      (hz.mono fun x hx hxK ↦ ⟨(hx hxK).1, (hx hxK).2.1 i⟩) (hw i).1]
    exact lineDeriv_complexDistribution (hg i) (hh i) hK
      (hz.mono fun x hx hxK ↦ ⟨(hx hxK).2.1 i, (hx hxK).2.2 i⟩) (hw i).2
  have hzero {u : E → ℝ} (hu : MemLp u 2 (volume : Measure E)) :
      MemSobolev 0 2 (complexDistribution hu) :=
    memSobolev_zero_iff.mpr ⟨_, rfl⟩
  have hΔ : MemSobolev 0 2 (Δ (complexDistribution hf)) := by
    rw [TemperedDistribution.laplacian_eq_sum b, Fin.sum_univ_two, hd, hd]
    exact (hzero (hh 0)).add (hzero (hh 1))
  simpa using Elliptic.memSobolev_of_laplacian (hzero hf) hΔ

/-- The representative supplied by Sobolev embedding agrees with the
original real field almost everywhere, not merely on a chosen test family. -/
theorem exists_continuous_ae_of_memSobolev_two
    (hE : Module.finrank ℝ E = 2) {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hs : MemSobolev 2 2 (complexDistribution hf)) :
    ∃ u : E → ℝ, Continuous u ∧ f =ᵐ[volume] u := by
  obtain ⟨u, hu⟩ := ModelSobolevEmbedding.memSobolev_hasBoundedContinuousRepresentative
    (by rw [hE]; norm_num) hs
  have he : (fun x ↦ (f x : ℂ)) =ᵐ[volume] (u : E → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((show MemLp (fun x ↦ (f x : ℂ)) 2 volume from hf.ofReal).locallyIntegrable one_le_two)
      u.continuous.locallyIntegrable
    intro η hη hηc
    let φ : 𝓢(E, ℂ) :=
      (hηc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hη)
    have H := hu φ
    rw [complexDistribution_apply] at H
    change (∫ x, (η x : ℂ) • (f x : ℂ)) = ∫ x, (η x : ℂ) • u x at H
    simpa only [Complex.coe_smul] using H
  exact ⟨fun x ↦ (u x).re, Complex.continuous_re.comp u.continuous,
    he.mono fun x hx ↦ by simpa using congrArg Complex.re hx⟩

/-- A compactly supported genuine weak H2 jet has a continuous scalar
representative; no representative regularity is supplied as an input. -/
theorem exists_continuous_ae (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g h : Fin 2 → E → ℝ} {K : Set E}
    (hf : MemLp f 2 (volume : Measure E)) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i, MemLp (h i) 2 volume) (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K → f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i, h i x = 0)
    (hw : ∀ i, HasWeakSecondLineDerivAt volume f (g i) (h i) (b i) (b i)) :
    ∃ u : E → ℝ, Continuous u ∧ f =ᵐ[volume] u := by
  apply exists_continuous_ae_of_memSobolev_two
    (by simpa using Module.finrank_eq_card_basis b.toBasis) hf
  exact memSobolev_two b hf hg hh hK hz hw

end SteklovLean.CompactWeakH2Continuous

/-- info: 'SteklovLean.CompactWeakH2Continuous.memSobolev_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakH2Continuous.memSobolev_two

/-- info: 'SteklovLean.CompactWeakH2Continuous.exists_continuous_ae_of_memSobolev_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakH2Continuous.exists_continuous_ae_of_memSobolev_two

/-- info: 'SteklovLean.CompactWeakH2Continuous.exists_continuous_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakH2Continuous.exists_continuous_ae
