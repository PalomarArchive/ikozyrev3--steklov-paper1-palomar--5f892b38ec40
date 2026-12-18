module

public import SteklovLean.HarmonicCutoffH3
public import SteklovLean.CompactSobolevC1Representative

@[expose] public section

/-! # Actual local C1 representatives of the weak harmonic graph -/

noncomputable section
open TemperedDistribution MeasureTheory Set Filter Function
open scoped ContDiff SchwartzMap LineDeriv Laplacian Topology BigOperators
namespace SteklovLean.HarmonicLocalC1
open WeakDeriv CompactWeakSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At each point of the original open weak harmonic domain, a real C1
function agrees with the original scalar almost everywhere on an open neighborhood. -/
theorem exists_local_rep (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    {z : E} (hz : z ∈ U) :
    ∃ V : Set E, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∃ r : E → ℝ, ContDiff ℝ 1 r ∧ f =ᵐ[volume.restrict V] r := by
  obtain ⟨ψ, hψ, hψc, hψU, hψone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open
      (isCompact_singleton (x := z)) hU (singleton_subset_iff.mpr hz)
  obtain ⟨hf, _, _, _, _, _⟩ := HarmonicCutoffH2.cutoff_h2 b hU H hh hψ hψc hψU
  have h3 := HarmonicCutoffH3.cutoff_h3 b hU H hh hψ hψc hψU hf
  obtain ⟨r, hr, hae⟩ := CompactSobolevC1Representative.exists_contDiff_ae
    (by simpa using Module.finrank_eq_card_basis b.toBasis) hf h3
  have hone : ∀ᶠ x in 𝓝 z, ψ x = 1 :=
    eventually_nhdsSet_iff_forall.mp hψone z (mem_singleton z)
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hone
  refine ⟨V ∩ U, hVo.inter hU, ⟨hzV, hz⟩, inter_subset_right, r, hr, ?_⟩
  filter_upwards [hae.filter_mono (ae_restrict_le),
    ae_restrict_mem (hVo.inter hU).measurableSet] with x hx hxV
  have hψx : ψ x = 1 := hV hxV.1
  change ψ x * f x = r x at hx
  rwa [hψx, one_mul] at hx

end SteklovLean.HarmonicLocalC1

/-- info: 'SteklovLean.HarmonicLocalC1.exists_local_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicLocalC1.exists_local_rep
