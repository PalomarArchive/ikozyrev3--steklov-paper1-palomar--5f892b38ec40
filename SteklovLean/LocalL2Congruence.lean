module

public import SteklovLean.WeakDerivativeLimits

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.LocalL2Congruence
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  (μ : Measure E) {U : Set E}

/-- Compact-local L2 membership is unchanged by equality on the test domain. -/
theorem memLp_on [BorelSpace E] {f g : E → ℝ}
    (h : ∀ x ∈ U, f x = g x)
    (hf : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp f 2 (μ.restrict K)) :
    ∀ K : Set E, IsCompact K → K ⊆ U → MemLp g 2 (μ.restrict K) := by
  intro K hK hKU
  apply (hf K hK hKU).ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact h x (hKU hx)

/-- Both slots of compact-local L2 convergence can be replaced on the test
 domain. No equality outside the chart or global L2 hypothesis is used. -/
theorem tendsto_on [BorelSpace E] {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ}
    (hf : ∀ n x, x ∈ U → f n x = g n x) (h0 : ∀ x ∈ U, f₀ x = g₀ x)
    (ht : WeakDerivativeLimits.TendstoLocallyL2 μ U f f₀) :
    WeakDerivativeLimits.TendstoLocallyL2 μ U g g₀ := by
  intro K hK hKU
  apply (ht K hK hKU).congr
  intro n
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [hf n x (hKU hx), h0 x (hKU hx)]

end SteklovLean.LocalL2Congruence

/-- info: 'SteklovLean.LocalL2Congruence.memLp_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalL2Congruence.memLp_on

/-- info: 'SteklovLean.LocalL2Congruence.tendsto_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalL2Congruence.tendsto_on
