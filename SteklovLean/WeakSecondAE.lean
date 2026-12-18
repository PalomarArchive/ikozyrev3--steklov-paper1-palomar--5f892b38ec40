module

public import SteklovLean.WeakDeriv

@[expose] public section

/-! # Almost-everywhere replacement of ordered weak second jets -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace SteklovLean.WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- All three slots of an ordered weak second jet may be replaced a.e. on
its test domain; both weak identities and every compact L² slot are preserved. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.congr_ae_on
    {f f' g g' h h' : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U)
    (hf : ∀ᵐ x ∂μ, x ∈ U → f x = f' x)
    (hg : ∀ᵐ x ∂μ, x ∈ U → g x = g' x)
    (hh : ∀ᵐ x ∂μ, x ∈ U → h x = h' x) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f' g' h' v w U := by
  refine ⟨⟨H.1.1.congr_ae_on hf hg, H.1.2.congr_ae_on hg hh⟩, ?_⟩
  intro K hK hKU
  obtain ⟨hfK, hgK, hhK⟩ := H.2 K hK hKU
  refine ⟨hfK.ae_eq ?_, hgK.ae_eq ?_, hhK.ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hf] with x hxK hx
    exact hx (hKU hxK)
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hg] with x hxK hx
    exact hx (hKU hxK)
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hh] with x hxK hx
    exact hx (hKU hxK)

end SteklovLean.WeakDeriv

/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.congr_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.congr_ae_on
