module

public import SteklovLean.WeakW12PhysicalCarrier
public import SteklovLean.RobinEnergyWeakTestPairing

@[expose] public section

/-! # Robin pairing from a weak W¹˒² carrier limit

This file identifies the physical gradient term in a Robin-completion limit
when the same approximating tests converge in the separated weak `W¹˒²`
space.  It is the common bridge needed by the intrinsic Poisson families.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RobinEnergyWeakW12Pairing

open WeakW12Carrier RobinEnergySeminorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b

variable [IsFiniteMeasureOnCompacts
  (Pointwise.riemannianMeasure (M := M) I μ b)]

/-- If Robin tests and their concrete weak `W¹˒²` carriers describe the same
finite functions, convergence in the two completions identifies the Robin
pairing with the physical differential of any chosen carrier representative
of the weak limit. -/
theorem inner_eq_of_mk_tendsto
    (t : ℕ → Test I dA ν)
    (c : ℕ → Carrier I μ b (fun _ : M ↦ 1) 0)
    (v : Carrier I μ b (fun _ : M ↦ 1) 0)
    (w : RobinEnergyCompletion.Space I dA ν)
    (hc : Tendsto
      (fun n ↦ (SeparationQuotient.mk (c n) :
        SteklovLean.WeakW12.Space I μ b (fun _ : M ↦ 1) 0))
      atTop (𝓝 (SeparationQuotient.mk v)))
    (hw : Tendsto
      (fun n ↦ (t n : RobinEnergyCompletion.Space I dA ν))
      atTop (𝓝 w))
    (hgradient : ∀ n,
      mvfderiv I (fn I dA ν (t n)) = (raw I μ b (c n)).2)
    (q : Test I dA ν) :
    Integrable (fun p ↦ (raw I μ b v).2 p
      (ContGrad.grad I (fn I dA ν q) p)) dA ∧
      inner ℝ w (q : RobinEnergyCompletion.Space I dA ν) =
        (∫ p, (raw I μ b v).2 p
          (ContGrad.grad I (fn I dA ν q) p) ∂dA) +
        ∫ p, (RobinEnergyCompletion.boundary I dA ν w : M → ℝ) p *
          fn I dA ν q p ∂ν := by
  obtain ⟨hG, hd, ht⟩ :=
    SteklovLean.WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto
      I μ b c v hc
  apply RobinEnergyWeakTestPairing.inner_eq I dA ν hw
    (raw I μ b v).2 hG
  · intro n
    rw [hgradient n]
    exact hd n
  · simpa only [hgradient] using ht

end SteklovLean.RobinEnergyWeakW12Pairing

/-- info: 'SteklovLean.RobinEnergyWeakW12Pairing.inner_eq_of_mk_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyWeakW12Pairing.inner_eq_of_mk_tendsto
