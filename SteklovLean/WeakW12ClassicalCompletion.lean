module

public import SteklovLean.WeakW12Classical

@[expose] public section

/-! # The original C¹ completion inside the full weak W12 space

For every continuous positive weight, the classical inclusion extends to a
linear isometry. Its range is exactly the closure of the classical functions
in the full weak space. Surjectivity is equivalent to classical density;
no density or identification of the two whole spaces is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12ClassicalCompletion
open MS WeakW12Classical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

variable (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

/-- Extension of the actual classical inclusion to its original completion. -/
def completionToWeak : W12 I μ b rho δ →L[ℝ] WeakW12.Space I μ b rho δ := by
  letI := WeakW12.completeSpace I μ b (δ := δ) hrho hpos
  exact (toWeak I μ b).toContinuousLinearMap.fromCompletion

/-- The extension agrees with the original function and differential on C¹ data. -/
theorem completionToWeak_coe (u : C1dT I μ b rho δ) :
    completionToWeak I μ b hrho hpos (u : W12 I μ b rho δ) = toWeak I μ b u := by
  let := WeakW12.completeSpace I μ b (δ := δ) hrho hpos
  exact ContinuousLinearMap.fromCompletion_apply_coe
    (toWeak I μ b).toContinuousLinearMap u

/-- The extension preserves the original weighted quadratic norm exactly. -/
theorem norm_completionToWeak (u : W12 I μ b rho δ) :
    ‖completionToWeak I μ b hrho hpos u‖ = ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [completionToWeak_coe, (toWeak I μ b).norm_map,
      UniformSpace.Completion.norm_coe]

/-- The original completion has a canonical isometric inclusion into full weak W12. -/
def completionIsometry : W12 I μ b rho δ →ₗᵢ[ℝ] WeakW12.Space I μ b rho δ where
  toLinearMap := (completionToWeak I μ b hrho hpos).toLinearMap
  norm_map' := norm_completionToWeak I μ b hrho hpos

/-- No elements of the original completion are lost by this inclusion. -/
theorem completionToWeak_injective :
    Function.Injective (completionToWeak I μ b (δ := δ) hrho hpos) :=
  (completionIsometry I μ b hrho hpos).injective

/-- Its scalar reading agrees with the original completion's weighted L² reading. -/
theorem scalar_completionToWeak (u : W12 I μ b rho δ) :
    WeakW12.scalar I μ b (completionToWeak I μ b hrho hpos u) =
      inclusionW12 I μ b rho δ u := by
  have h := inclusionW12_unique I μ b rho δ
    ((WeakW12.scalar I μ b).comp (completionToWeak I μ b hrho hpos)) (by
      intro v
      change inclusionCLM I μ b rho δ v =
        WeakW12.scalar I μ b (completionToWeak I μ b hrho hpos (v : W12 I μ b rho δ))
      rw [completionToWeak_coe, scalar_toWeak])
  exact (DFunLike.congr_fun h u).symm

/-- The image of the original complete space is closed in the full weak space. -/
theorem isClosed_range_completionToWeak :
    IsClosed (Set.range (completionToWeak I μ b (δ := δ) hrho hpos)) :=
  (completionIsometry I μ b hrho hpos).isometry.isClosedEmbedding.isClosed_range

/-- The image is exactly the weak-norm closure of the original C¹ functions. -/
theorem range_completionToWeak :
    Set.range (completionToWeak I μ b (δ := δ) hrho hpos) =
      closure (Set.range (toWeak I μ b (rho := rho) (δ := δ))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_closure.preimage (completionToWeak I μ b hrho hpos).continuous
    | ih v =>
        rw [completionToWeak_coe]
        exact subset_closure ⟨v, rfl⟩
  · apply closure_minimal _ (isClosed_range_completionToWeak I μ b hrho hpos)
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : W12 I μ b rho δ), completionToWeak_coe I μ b hrho hpos u⟩

/-- Surjectivity still requires, and is equivalent to, classical density in full weak W12. -/
theorem completionToWeak_surjective_iff_density :
    Function.Surjective (completionToWeak I μ b (δ := δ) hrho hpos) ↔
      DenseRange (toWeak I μ b (rho := rho) (δ := δ)) := by
  rw [← Set.range_eq_univ, range_completionToWeak, denseRange_iff_closure_range]

end SteklovLean.WeakW12ClassicalCompletion

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.completionToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.completionToWeak

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.completionToWeak_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.completionToWeak_coe

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.norm_completionToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.norm_completionToWeak

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.completionIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.completionIsometry

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.completionToWeak_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.completionToWeak_injective

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.scalar_completionToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.scalar_completionToWeak

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.isClosed_range_completionToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.isClosed_range_completionToWeak

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.range_completionToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.range_completionToWeak

/-- info: 'SteklovLean.WeakW12ClassicalCompletion.completionToWeak_surjective_iff_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalCompletion.completionToWeak_surjective_iff_density
