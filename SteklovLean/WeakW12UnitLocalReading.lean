module

public import SteklovLean.WeakW12ScalarClasses

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12UnitLocalReading
open WeakW12Carrier WeakW12Quadratic GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b

public theorem unit_zero : MS.mu0 I μ b (fun _ : M ↦ 1) 0 = dA := by
  change (dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0)) = dA
  rw [Pointwise.wt_one]
  exact withDensity_one

theorem memLp (u : Carrier I μ b (fun _ : M ↦ 1) 0) : MemLp (raw I μ b u).1 2 dA := by
  have h := (data I μ b u).value_mem
  rwa [unit_zero] at h

/-- The actual unweighted scalar read on a set, bounded by full weak W12 energy. -/
def restriction (S : Set M) : Carrier I μ b (fun _ : M ↦ 1) 0 →L[ℝ] Lp ℝ 2 ((dA).restrict S) := by
  let L : Carrier I μ b (fun _ : M ↦ 1) 0 →ₗ[ℝ] Lp ℝ 2 ((dA).restrict S) := {
    toFun := fun u ↦ ((memLp I μ b u).restrict S).toLp (raw I μ b u).1
    map_add' := fun u v ↦ MemLp.toLp_add ((memLp I μ b u).restrict S) ((memLp I μ b v).restrict S)
    map_smul' := fun a u ↦ MemLp.toLp_const_smul a ((memLp I μ b u).restrict S) }
  refine L.mkContinuous 1 (fun u ↦ ?_)
  change ‖((memLp I μ b u).restrict S).toLp (raw I μ b u).1‖ ≤ 1*‖u‖
  rw [Lp.norm_toLp, one_mul]
  have h := WeakW12ScalarClasses.value_term_le_norm I μ b u
  rw [unit_zero] at h
  exact (ENNReal.toReal_mono (memLp I μ b u).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)).trans h

theorem restriction_ae (S : Set M) (u : Carrier I μ b (fun _ : M ↦ 1) 0) :
    (restriction I μ b S u : M → ℝ) =ᵐ[(dA).restrict S] (raw I μ b u).1 :=
  ((memLp I μ b u).restrict S).coeFn_toLp

end SteklovLean.WeakW12UnitLocalReading

/-- info: 'SteklovLean.WeakW12UnitLocalReading.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12UnitLocalReading.memLp

/-- info: 'SteklovLean.WeakW12UnitLocalReading.restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12UnitLocalReading.restriction

/-- info: 'SteklovLean.WeakW12UnitLocalReading.restriction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12UnitLocalReading.restriction_ae
