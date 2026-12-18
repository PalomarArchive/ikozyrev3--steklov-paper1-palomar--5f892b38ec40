module

public import SteklovLean.LinearWeakHarmonicTransport

@[expose] public section

/-! # Linear transport of the true local weak harmonic graph

The source and target norms may differ. The genuine Haar comparison factor
transports integrability and cancels from the harmonic identity. Compact L2
transport includes measurability and uses the actual inverse compact image.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LinearWeakSecondTransport
open WeakDeriv AffineHaarWeakTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F)

/-- A local second weak graph transports with both identities and all three
local L2 slots through an arbitrary linear equivalence of Haar spaces. -/
theorem second {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 ν (f ∘ L.symm) (g ∘ L.symm)
      (h ∘ L.symm) (L v) (L w) (L '' U) := by
  have Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U :=
    ⟨H.1.1, fun K hK hKU ↦ ⟨(H.2 K hK hKU).1, (H.2 K hK hKU).2.1⟩⟩
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U :=
    ⟨H.1.2, fun K hK hKU ↦ (H.2 K hK hKU).2⟩
  exact (LinearWeakHarmonicTransport.weak_graph μ ν L Hfg).second
    (LinearWeakHarmonicTransport.weak_graph μ ν L Hgh)

end SteklovLean.LinearWeakSecondTransport

/-- info: 'SteklovLean.LinearWeakSecondTransport.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearWeakSecondTransport.second
