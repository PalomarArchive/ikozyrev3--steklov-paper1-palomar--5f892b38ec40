module

public import SteklovLean.WeakW12Classical

@[expose] public section

/-! # The physical pairing of intrinsic weak covectors

The metric dual uses exactly the Riesz map of the original tangent metric.
Polarization derives measurability from the existing weak chart identities,
without treating a weak representative as a classically differentiable function.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakCovectorPairing

section Fibre
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Raising the index in the original Riemannian metric. -/
def dual (p : M) (α : TangentSpace I p →L[ℝ] ℝ) : TangentSpace I p :=
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  (InnerProductSpace.toDual ℝ (TangentSpace I p)).symm α

/-- The original covector evaluated on the metric dual of the second covector. -/
def pair (p : M) (α β : TangentSpace I p →L[ℝ] ℝ) : ℝ := α (dual I p β)

theorem norm_dual (p : M) (α : TangentSpace I p →L[ℝ] ℝ) : ‖dual I p α‖ = ‖α‖ := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  exact (InnerProductSpace.toDual ℝ (TangentSpace I p)).symm.norm_map α

theorem pair_eq_inner (p : M) (α β : TangentSpace I p →L[ℝ] ℝ) :
    pair I p α β = inner ℝ (dual I p α) (dual I p β) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm

theorem pair_symm (p : M) (α β : TangentSpace I p →L[ℝ] ℝ) :
    pair I p α β = pair I p β α := by
  rw [pair_eq_inner, pair_eq_inner]
  exact real_inner_comm _ _

theorem pair_sub_right (p : M) (α β γ : TangentSpace I p →L[ℝ] ℝ) :
    pair I p α (β - γ) = pair I p α β - pair I p α γ := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  simp only [pair, dual, map_sub]

theorem norm_pair_le (p : M) (α β : TangentSpace I p →L[ℝ] ℝ) :
    ‖pair I p α β‖ ≤ ‖α‖ * ‖β‖ := by
  exact (α.le_opNorm (dual I p β)).trans_eq (congrArg (fun t : ℝ ↦ ‖α‖ * t) (norm_dual I p β))

/-- Polarization uses only norms whose measurability already follows from weak identities. -/
theorem pair_polarization (p : M) (α β : TangentSpace I p →L[ℝ] ℝ) :
    pair I p α β = (‖α + β‖ ^ 2 - ‖α‖ ^ 2 - ‖β‖ ^ 2) / 2 := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  have ha : dual I p (α + β) = dual I p α + dual I p β := map_add _ _ _
  have hn := norm_add_sq_real (dual I p α) (dual I p β)
  rw [← ha, norm_dual, norm_dual, norm_dual, ← pair_eq_inner] at hn
  linarith

end Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Actual weak covectors have a measurable physical pairing in every original weighted measure. -/
theorem measurable {f g : M → ℝ} {G J : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (hg : WeakFirstChartSemantics.HasWeakDifferential I μ b g J) (w : M → ℝ≥0∞) :
    AEStronglyMeasurable (fun p ↦ pair I p (G p) (J p))
      ((Pointwise.riemannianMeasure I μ b).withDensity w) := by
  have hG := hf.norm_measurable I μ b w
  have hJ := hg.norm_measurable I μ b w
  have hA := (hf.add I μ b hg).norm_measurable I μ b w
  have h := ((hA.pow 2).sub (hG.pow 2)).sub (hJ.pow 2)
  exact (h.div₀ aestronglyMeasurable_const).congr (Eventually.of_forall fun p ↦ (pair_polarization I p (G p) (J p)).symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- On a classical test this is literally the gradient term in the old physical Green formula. -/
theorem pair_mvfderiv (p : M) (α : TangentSpace I p →L[ℝ] ℝ) (f : M → ℝ) :
    pair I p α (mvfderiv I f p) = α (ContGrad.grad I f p) := rfl

end SteklovLean.WeakCovectorPairing

/-- info: 'SteklovLean.WeakCovectorPairing.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.dual

/-- info: 'SteklovLean.WeakCovectorPairing.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair

/-- info: 'SteklovLean.WeakCovectorPairing.norm_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.norm_dual

/-- info: 'SteklovLean.WeakCovectorPairing.pair_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair_eq_inner

/-- info: 'SteklovLean.WeakCovectorPairing.pair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair_symm

/-- info: 'SteklovLean.WeakCovectorPairing.pair_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair_sub_right

/-- info: 'SteklovLean.WeakCovectorPairing.norm_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.norm_pair_le

/-- info: 'SteklovLean.WeakCovectorPairing.pair_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair_polarization

/-- info: 'SteklovLean.WeakCovectorPairing.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.measurable

/-- info: 'SteklovLean.WeakCovectorPairing.pair_mvfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCovectorPairing.pair_mvfderiv
