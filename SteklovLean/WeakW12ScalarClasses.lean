module

public import SteklovLean.WeakW12Quadratic

@[expose] public section

/-! # Faithful scalar realization of the full first-order weak quotient

The exact quadratic seminorm identifies precisely equal weighted scalar
classes, because the weak differential is uniquely determined. The separated
space embeds continuously and injectively in the original weighted L² space.
This module does not assert completeness or smooth density.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12ScalarClasses
open WeakW12Carrier WeakW12Quadratic GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- The exact energy bounds its original scalar L² slot with constant one. -/
theorem value_term_le_norm (u : Carrier I μ b rho δ) :
    weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ≤ ‖u‖ := by
  rw [norm_eq_energyNorm]
  have h := energyNorm_sq I μ b u
  have hn : 0 ≤ energyNorm I μ b u := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ))]

/-- Vanishing energy is exactly vanishing of the original scalar class. -/
theorem norm_eq_zero_iff_value_ae_zero (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u : Carrier I μ b rho δ) :
    ‖u‖ = 0 ↔ (raw I μ b u).1 =ᵐ[MS.mu0 I μ b rho δ] 0 := by
  constructor
  · intro h
    apply (weakLpTerm_eq_zero_iff (data I μ b u).value_mem).mp
    exact le_antisymm ((value_term_le_norm I μ b u).trans_eq h) (weakLpTerm_nonneg _ _)
  · intro h
    have h0 := (weakLpTerm_eq_zero_iff (data I μ b u).value_mem).mpr h
    have hg := gradient_unique I μ b hrho hpos u 0 h
    have hgz : (fun p ↦ ‖(raw I μ b u).2 p‖) =ᵐ[MS.mu1 I μ b rho δ] 0 := by
      filter_upwards [hg] with p hp
      change (raw I μ b u).2 p = 0 at hp
      change ‖(raw I μ b u).2 p‖ = 0
      rw [hp]
      exact (norm_zero (E := TangentSpace I p →L[ℝ] ℝ))
    have h1 := (weakLpTerm_eq_zero_iff (data I μ b u).gradient_mem).mpr hgz
    have hs := energyNorm_sq I μ b u
    rw [h0, h1] at hs
    rw [norm_eq_energyNorm]
    nlinarith [Real.sqrt_nonneg (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2)]

/-- Distance zero is exactly equality of the weighted scalar representatives. -/
theorem dist_eq_zero_iff_value_ae_eq (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : Carrier I μ b rho δ) :
    dist u v = 0 ↔ (raw I μ b u).1 =ᵐ[MS.mu0 I μ b rho δ] (raw I μ b v).1 := by
  rw [dist_eq_norm, norm_eq_zero_iff_value_ae_zero I μ b hrho hpos]
  change (fun p ↦ (raw I μ b u).1 p - (raw I μ b v).1 p) =ᵐ[MS.mu0 I μ b rho δ] 0 ↔ _
  exact eventually_congr (Eventually.of_forall fun p ↦ sub_eq_zero)

/-- The full weak Hausdorff quotient consists of exactly the scalar a.e. classes. -/
theorem separation_eq_iff_value_ae_eq (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : Carrier I μ b rho δ) :
    SeparationQuotient.mk u = SeparationQuotient.mk v ↔
      (raw I μ b u).1 =ᵐ[MS.mu0 I μ b rho δ] (raw I μ b v).1 := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
  exact dist_eq_zero_iff_value_ae_eq I μ b hrho hpos u v

/-- The original scalar component as a weighted L² class. -/
def valueToW02Linear : Carrier I μ b rho δ →ₗ[ℝ] W02 I μ b rho δ where
  toFun u := (data I μ b u).value_mem.toLp _
  map_add' u v := MemLp.toLp_add (data I μ b u).value_mem (data I μ b v).value_mem
  map_smul' a u := MemLp.toLp_const_smul a (data I μ b u).value_mem

/-- The scalar projection is bounded by the exact quadratic energy. -/
theorem norm_valueToW02Linear_le (u : Carrier I μ b rho δ) :
    ‖valueToW02Linear I μ b u‖ ≤ ‖u‖ := by
  change ‖(data I μ b u).value_mem.toLp _‖ ≤ ‖u‖
  rw [Lp.norm_toLp]
  exact value_term_le_norm I μ b u

/-- Continuous scalar inclusion of the full first-order weak graph. -/
def valueToW02 : Carrier I μ b rho δ →L[ℝ] W02 I μ b rho δ :=
  (valueToW02Linear I μ b).mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_valueToW02Linear_le I μ b u)

/-- The scalar inclusion on the separated full weak graph. -/
def separatedValueToW02 :
    SeparationQuotient (Carrier I μ b rho δ) →L[ℝ] W02 I μ b rho δ :=
  SeparationQuotient.liftCLM (valueToW02 I μ b)
    (fun _ _ h ↦ (h.map (valueToW02 I μ b).continuous).eq)

/-- The Hausdorff weak graph has no extra independent derivative classes. -/
theorem separatedValueToW02_injective (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) :
    Function.Injective (separatedValueToW02 I μ b (rho := rho) (δ := δ)) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk y
  apply (separation_eq_iff_value_ae_eq I μ b hrho hpos u v).mpr
  exact (MemLp.toLp_eq_toLp_iff (data I μ b u).value_mem (data I μ b v).value_mem).mp hxy

end SteklovLean.WeakW12ScalarClasses

/-- info: 'SteklovLean.WeakW12ScalarClasses.value_term_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.value_term_le_norm

/-- info: 'SteklovLean.WeakW12ScalarClasses.norm_eq_zero_iff_value_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.norm_eq_zero_iff_value_ae_zero

/-- info: 'SteklovLean.WeakW12ScalarClasses.dist_eq_zero_iff_value_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.dist_eq_zero_iff_value_ae_eq

/-- info: 'SteklovLean.WeakW12ScalarClasses.separation_eq_iff_value_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.separation_eq_iff_value_ae_eq

/-- info: 'SteklovLean.WeakW12ScalarClasses.valueToW02Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.valueToW02Linear

/-- info: 'SteklovLean.WeakW12ScalarClasses.norm_valueToW02Linear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.norm_valueToW02Linear_le

/-- info: 'SteklovLean.WeakW12ScalarClasses.valueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.valueToW02

/-- info: 'SteklovLean.WeakW12ScalarClasses.separatedValueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.separatedValueToW02

/-- info: 'SteklovLean.WeakW12ScalarClasses.separatedValueToW02_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ScalarClasses.separatedValueToW02_injective
