module

public import SteklovLean.WeakW12Completeness
public import Mathlib.Analysis.InnerProductSpace.OfNorm

@[expose] public section

/-! # The full weak weighted first-order Hilbert space

This is the Hausdorff quotient of all actual finite weak scalar/covector
pairs, with exactly their original quadratic norm. Completeness and the inner
product are derived. Identification with the earlier smooth completion and
bounded or compact boundary trace are not assumed here.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace

namespace SteklovLean.WeakW12
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses WeakW12Completeness GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable (rho : M → ℝ) (δ : ℝ)

/-- All finite first-order weak scalar classes, with the original energy norm. -/
abbrev Space := SeparationQuotient (Carrier I μ b rho δ)

variable {rho δ}

/-- The separated norm retains the original quadratic energy exactly. -/
theorem norm_mk (u : Carrier I μ b rho δ) :
    ‖(SeparationQuotient.mk u : Space I μ b rho δ)‖ = energyNorm I μ b u :=
  (SeparationQuotient.norm_mk u).trans (norm_eq_energyNorm I μ b u)

/-- The quotient norm has exactly the two original weighted energies. -/
theorem norm_mk_sq (u : Carrier I μ b rho δ) :
    ‖(SeparationQuotient.mk u : Space I μ b rho δ)‖ ^ 2 =
      weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2 := by
  rw [norm_mk, energyNorm_sq]

/-- The full weak scalar quotient obeys the parallelogram identity. -/
theorem parallelogram (x y : Space I μ b rho δ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub]
  simpa only [norm_mk] using energyNorm_parallelogram I μ b u v

/-- The inner product is constructed from the exact energy, without renorming. -/
instance innerProductSpace : InnerProductSpace ℝ (Space I μ b rho δ) :=
  @InnerProductSpace.ofNorm ℝ inferInstance (Space I μ b rho δ) inferInstance inferInstance
    (fun x y ↦ by simpa only [sq] using parallelogram I μ b x y)

/-- The inner square of an actual weak representative is its original energy. -/
theorem inner_self_mk (u : Carrier I μ b rho δ) :
    inner ℝ (SeparationQuotient.mk u : Space I μ b rho δ) (SeparationQuotient.mk u) =
      weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_mk_sq]

/-- The full weak space is complete for every continuous positive weight. -/
theorem completeSpace (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    CompleteSpace (Space I μ b rho δ) := completeSpace_weakSeparated I μ b hrho hpos

/-- Faithful scalar reading of the full weak Hilbert carrier. -/
def scalar : Space I μ b rho δ →L[ℝ] W02 I μ b rho δ := separatedValueToW02 I μ b

/-- Two elements are equal when their original weighted scalar classes agree. -/
theorem scalar_injective (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) :
    Function.Injective (scalar I μ b (rho := rho) (δ := δ)) :=
  separatedValueToW02_injective I μ b hrho hpos

end SteklovLean.WeakW12

/-- info: 'SteklovLean.WeakW12.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.Space

/-- info: 'SteklovLean.WeakW12.norm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.norm_mk

/-- info: 'SteklovLean.WeakW12.norm_mk_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.norm_mk_sq

/-- info: 'SteklovLean.WeakW12.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.parallelogram

/-- info: 'SteklovLean.WeakW12.innerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.innerProductSpace

/-- info: 'SteklovLean.WeakW12.inner_self_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.inner_self_mk

/-- info: 'SteklovLean.WeakW12.completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.completeSpace

/-- info: 'SteklovLean.WeakW12.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.scalar

/-- info: 'SteklovLean.WeakW12.scalar_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12.scalar_injective
