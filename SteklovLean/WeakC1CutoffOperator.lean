module

public import SteklovLean.WeakW12C1Cutoff

@[expose] public section

/-! # Bounded C1 multiplication on the original full weak space
The actual C1 product and its original energy estimate descend to the same
separated weak quotient. No second derivative of the cutoff is required.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakC1CutoffOperator
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses WeakW12FieldLimits
open WeakW12CutoffEstimates GenuineWeakW22 MS
open WeakFirstChartSemantics WeakW12Classical ClosableManifold InvariantFieldChartLimits WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

open WeakW12C1Cutoff

variable {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ)
  (hχc : HasCompactSupport χ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

/-- Cutoff multiplication is linear on the original weak representatives. -/
def cutoffLinear : Carrier I μ b rho δ →ₗ[ℝ] Carrier I μ b rho δ where
  toFun := cutoffRaw I μ b hχ hχc hrho hpos
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · funext p
      exact mul_add _ _ _
    · funext p
      change χ p • ((raw I μ b u).2 p + (raw I μ b v).2 p) +
        ((raw I μ b u).1 p + (raw I μ b v).1 p) • mvfderiv I χ p =
        (χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) +
        (χ p • (raw I μ b v).2 p + (raw I μ b v).1 p • mvfderiv I χ p)
      simp only [smul_add, add_smul]
      abel
  map_smul' a u := by
    apply Subtype.ext
    apply Prod.ext
    · funext p
      change χ p * (a * (raw I μ b u).1 p) = a * (χ p * (raw I μ b u).1 p)
      ring
    · funext p
      change χ p • (a • (raw I μ b u).2 p) +
        (a * (raw I μ b u).1 p) • mvfderiv I χ p =
        a • (χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p)
      simp only [smul_add, smul_smul, mul_comm (χ p) a]

/-- The previously derived uniform energy bound makes the raw action continuous. -/
def cutoffRawCLM : Carrier I μ b rho δ →L[ℝ] Carrier I μ b rho δ :=
  (cutoffLinear (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).mkContinuous
    (exists_cutoff_data_bound (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).choose (fun u ↦ by
      change ‖cutoffRaw I μ b hχ hχc hrho hpos u‖ ≤ _
      rw [norm_eq_energyNorm, energyNorm, raw_cutoffRaw]
      exact ((exists_cutoff_data_bound (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).choose_spec.2 u).2)

/-- Compact C1 multiplication acts continuously on the full weak scalar quotient. -/
def cutoff : WeakW12.Space I μ b rho δ →L[ℝ] WeakW12.Space I μ b rho δ :=
  let T := (SeparationQuotient.mkCLM ℝ (Carrier I μ b rho δ)).comp
    (cutoffRawCLM I μ b hχ hχc hrho hpos)
  SeparationQuotient.liftCLM T (fun _ _ h ↦ (h.map T.continuous).eq)

/-- On every representative the quotient operator is the literal product action. -/
theorem cutoff_mk (u : Carrier I μ b rho δ) :
    cutoff I μ b hχ hχc hrho hpos (SeparationQuotient.mk u) =
      SeparationQuotient.mk (cutoffRaw I μ b hχ hχc hrho hpos u) := rfl


end SteklovLean.WeakC1CutoffOperator

/-- info: 'SteklovLean.WeakC1CutoffOperator.cutoffLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1CutoffOperator.cutoffLinear

/-- info: 'SteklovLean.WeakC1CutoffOperator.cutoffRawCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1CutoffOperator.cutoffRawCLM

/-- info: 'SteklovLean.WeakC1CutoffOperator.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1CutoffOperator.cutoff

/-- info: 'SteklovLean.WeakC1CutoffOperator.cutoff_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1CutoffOperator.cutoff_mk
