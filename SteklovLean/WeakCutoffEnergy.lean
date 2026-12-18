module

public import SteklovLean.WeakSupportedVolume
public import SteklovLean.WeakW12C1Cutoff

@[expose] public section

/-! # Integrable separation of the physical cutoff energy
Both terms of the actual C1 product rule are separately integrable in the
original unrestricted physical measure. Compact weak energy and the original
weak product supply the estimates; no Green identity is an input.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakCutoffEnergy
open WeakW12Carrier WeakCovectorPairing

section Fibre
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Bilinearity of the original metric pairing in the actual cutoff covector. -/
theorem pair_smul_add (p : M) (α β γ : TangentSpace I p →L[ℝ] ℝ) (a c : ℝ) :
    pair I p α (a • β + c • γ) = a * pair I p α β + c * pair I p α γ := by
  calc
    _ = pair I p (a • β + c • γ) α := pair_symm I p _ _
    _ = a * pair I p β α + c * pair I p γ α := rfl
    _ = _ := by rw [pair_symm I p β α, pair_symm I p γ α]

end Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hrho hpos

/-- A compact continuous scalar makes the physical pairing of any two original
weak differentials globally integrable, without compact support of either input. -/
theorem integrable_weighted_pair {χ : M → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (u v : Carrier I μ b rho δ) :
    Integrable (fun p ↦ χ p * pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p))
      (Pointwise.riemannianMeasure I μ b) := by
  obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuous hχ
  have hi := (WeakCompactEnergy.integrable_pair I μ b hrho hpos hχc u v).bdd_mul
    hχ.aestronglyMeasurable (Eventually.of_forall hB)
  exact (WeakSupportedVolume.integrable_integral_of_zero_off
    (Pointwise.riemannianMeasure I μ b) hχc.measurableSet hi
    (Eventually.of_forall fun p hp ↦ by
      rw [image_eq_zero_of_notMem_tsupport hp, zero_mul])).1

/-- The energy of the literal weak C1 product splits into two independently
integrable physical terms. The derivative of the cutoff is kept explicitly. -/
theorem split_energy {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ)
    (hχc : HasCompactSupport χ) (u v : Carrier I μ b rho δ) :
    let rm := Pointwise.riemannianMeasure I μ b
    Integrable (fun p ↦ χ p * pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)) rm ∧
    Integrable (fun p ↦ (raw I μ b v).1 p * pair I p ((raw I μ b u).2 p) (mvfderiv I χ p)) rm ∧
    (∫ p, pair I p ((raw I μ b u).2 p)
      (χ p • (raw I μ b v).2 p + (raw I μ b v).1 p • mvfderiv I χ p) ∂rm) =
      (∫ p, χ p * pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p) ∂rm) +
        ∫ p, (raw I μ b v).1 p * pair I p ((raw I μ b u).2 p) (mvfderiv I χ p) ∂rm := by
  intro rm
  have hm := integrable_weighted_pair I μ b hrho hpos hχ.continuous hχc u v
  let w := WeakW12C1Cutoff.cutoffRaw I μ b hχ hχc hrho hpos v
  have hz : ∀ p, p ∉ tsupport χ → (raw I μ b w).2 p = 0 := by
    intro p hp
    change χ p • (raw I μ b v).2 p + (raw I μ b v).1 p • mvfderiv I χ p = 0
    rw [image_eq_zero_of_notMem_tsupport hp, WeakCompactSupport.differential_zero_off_support I hp]
    simp only [zero_smul, smul_zero, add_zero]
  have hi := (WeakSupportedVolume.integrable_integral_of_zero_off rm hχc.measurableSet
    (WeakCompactEnergy.integrable_pair I μ b hrho hpos hχc u w)
    (Eventually.of_forall fun p hp ↦
      (pair_symm I p ((raw I μ b u).2 p) ((raw I μ b w).2 p)).trans
        (congrArg (fun α : TangentSpace I p →L[ℝ] ℝ ↦ α (dual I p ((raw I μ b u).2 p))) (hz p hp)))).1
  have he (p : M) := pair_smul_add I p ((raw I μ b u).2 p) ((raw I μ b v).2 p)
    (mvfderiv I χ p) (χ p) ((raw I μ b v).1 p)
  have hd : Integrable (fun p ↦ (raw I μ b v).1 p * pair I p ((raw I μ b u).2 p) (mvfderiv I χ p)) rm :=
    (hi.sub hm).congr (Eventually.of_forall fun p ↦ by
      change pair I p ((raw I μ b u).2 p)
        (χ p • (raw I μ b v).2 p + (raw I μ b v).1 p • mvfderiv I χ p) -
        χ p * pair I p ((raw I μ b u).2 p) ((raw I μ b v).2 p) = _
      linarith [he p])
  refine ⟨hm, hd, ?_⟩
  exact (integral_congr_ae (Eventually.of_forall he)).trans (integral_add hm hd)

end SteklovLean.WeakCutoffEnergy

/-- info: 'SteklovLean.WeakCutoffEnergy.pair_smul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCutoffEnergy.pair_smul_add

/-- info: 'SteklovLean.WeakCutoffEnergy.integrable_weighted_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCutoffEnergy.integrable_weighted_pair

/-- info: 'SteklovLean.WeakCutoffEnergy.split_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCutoffEnergy.split_energy
