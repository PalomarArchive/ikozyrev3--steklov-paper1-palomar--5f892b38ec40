module

public import SteklovLean.WeakW12ClassicalCompletion

@[expose] public section

/-! # Canonical completion equivalence and determination on classical inputs
Surjectivity is an explicit premise in this general module. Paper geometry
supplies it in the specialization; the original map and scalar reading persist.
-/
noncomputable section
open Bundle Manifold MeasureTheory Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.WeakW12CompletionEquiv
open MS WeakW12Classical WeakW12ClassicalCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hsurj : Surjective (completionToWeak I μ b (δ := δ) hrho hpos))

/-- The existing isometric map becomes an equivalence; its forward map is unchanged. -/
def completionEquiv : W12 I μ b rho δ ≃ₗᵢ[ℝ] WeakW12.Space I μ b rho δ :=
  LinearIsometryEquiv.ofSurjective (completionIsometry I μ b hrho hpos) hsurj

theorem completionEquiv_apply (u : W12 I μ b rho δ) :
    completionEquiv I μ b hrho hpos hsurj u = completionToWeak I μ b hrho hpos u := rfl

theorem completionEquiv_coe (u : C1dT I μ b rho δ) :
    completionEquiv I μ b hrho hpos hsurj (u : W12 I μ b rho δ) = toWeak I μ b u :=
  completionToWeak_coe I μ b hrho hpos u

theorem completionEquiv_symm_coe (u : C1dT I μ b rho δ) :
    (completionEquiv I μ b hrho hpos hsurj).symm (toWeak I μ b u) =
      (u : W12 I μ b rho δ) := by
  rw [← completionEquiv_coe I μ b hrho hpos hsurj u, LinearIsometryEquiv.symm_apply_apply]

/-- In the reverse direction, the literal weighted scalar class is also preserved. -/
theorem scalar_symm (u : WeakW12.Space I μ b rho δ) :
    inclusionW12 I μ b rho δ ((completionEquiv I μ b hrho hpos hsurj).symm u) =
      WeakW12.scalar I μ b u := by
  rw [← scalar_completionToWeak I μ b hrho hpos]
  change WeakW12.scalar I μ b
    (completionEquiv I μ b hrho hpos hsurj ((completionEquiv I μ b hrho hpos hsurj).symm u)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

include hsurj

/-- Equality on the original classical carrier determines any bounded map
on the entire weak space once the actual completion map is onto. -/
theorem ext_on_classical (T S : WeakW12.Space I μ b rho δ →L[ℝ] Z)
    (h : ∀ u : C1dT I μ b rho δ, T (toWeak I μ b u) = S (toWeak I μ b u)) : T = S := by
  have he (v : W12 I μ b rho δ) : T (completionToWeak I μ b hrho hpos v) =
      S (completionToWeak I μ b hrho hpos v) := by
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u => simpa only [completionToWeak_coe] using h u
  ext x
  obtain ⟨v, rfl⟩ := hsurj x
  exact he v

end SteklovLean.WeakW12CompletionEquiv

/-- info: 'SteklovLean.WeakW12CompletionEquiv.completionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.completionEquiv

/-- info: 'SteklovLean.WeakW12CompletionEquiv.completionEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.completionEquiv_apply

/-- info: 'SteklovLean.WeakW12CompletionEquiv.completionEquiv_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.completionEquiv_coe

/-- info: 'SteklovLean.WeakW12CompletionEquiv.completionEquiv_symm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.completionEquiv_symm_coe

/-- info: 'SteklovLean.WeakW12CompletionEquiv.scalar_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.scalar_symm

/-- info: 'SteklovLean.WeakW12CompletionEquiv.ext_on_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompletionEquiv.ext_on_classical
