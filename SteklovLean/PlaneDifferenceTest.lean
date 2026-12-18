module

public import SteklovLean.EnergyPairTest
public import Mathlib.Topology.MetricSpace.Thickening
public import SteklovLean.PlaneDifferenceIntegration

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.PlaneDifferenceTest
open PlaneDifferenceIntegration

/-- Directional finite differences preserve the C2 regularity required by actual tests. -/
theorem regular {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (v : ℝ × ℝ) (h : ℝ) :
    ContDiff ℝ 2 (quotient φ v h) :=
  ((hφ.comp (contDiff_id.add contDiff_const)).sub hφ).div_const h

/-- The support lies in the union of the original and backward-translated supports. -/
theorem support (φ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (h : ℝ) :
    tsupport (quotient φ v h) ⊆
      (fun x ↦ x + h • v) ⁻¹' tsupport φ ∪ tsupport φ := by
  have hm : tsupport (quotient φ v h) ⊆
      tsupport (fun x ↦ φ (x + h • v) - φ x) := by
    change tsupport (fun x ↦ (φ (x + h • v) - φ x) / h) ⊆ _
    simpa only [div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := fun x ↦ φ (x + h • v) - φ x)
        (g := fun _ ↦ h⁻¹))
  exact hm.trans ((tsupport_sub _ _).trans (union_subset_union
    (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const)) Subset.rfl))

/-- Compact support survives translation and subtraction, for every fixed step. -/
theorem compact {φ : ℝ × ℝ → ℝ} (hc : HasCompactSupport φ) (v : ℝ × ℝ) (h : ℝ) :
    HasCompactSupport (quotient φ v h) := by
  have ht := hc.comp_homeomorph (Homeomorph.addRight (h • v))
  have hs := ht.sub hc
  have hm := hs.mul_right (f' := fun _ ↦ h⁻¹)
  change HasCompactSupport (fun x ↦ (φ (x + h • v) - φ x) * h⁻¹) at hm
  change HasCompactSupport (fun x ↦ (φ (x + h • v) - φ x) / h)
  simpa only [div_eq_mul_inv] using hm

/-- The finite difference is an admissible pair test when both supports stay in the chart. -/
theorem admissible {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) {U : Set (ℝ × ℝ)} (hU : tsupport φ ⊆ U)
    (v : ℝ × ℝ) (h : ℝ)
    (hs : (fun x ↦ x + h • v) ⁻¹' tsupport φ ⊆ U) :
    ContDiff ℝ 2 (quotient φ v h) ∧ HasCompactSupport (quotient φ v h) ∧
      tsupport (quotient φ v h) ⊆ U :=
  ⟨regular hφ v h, compact hc v h, (support φ v h).trans (union_subset hs hU)⟩

/-- Compact containment supplies a uniform positive allowance for the displacement;
there is no extra shifted-support hypothesis. -/
theorem small_displacement {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hU : tsupport φ ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
      ContDiff ℝ 2 (quotient φ v h) ∧ HasCompactSupport (quotient φ v h) ∧
        tsupport (quotient φ v h) ⊆ U := by
  obtain ⟨δ, hδ, hb⟩ := hc.exists_thickening_subset_open ho hU
  refine ⟨δ, hδ, fun v h hh ↦ admissible hφ hc hU v h ?_⟩
  intro x hx
  apply hb
  apply Metric.mem_thickening_iff.mpr
  refine ⟨x + h • v, hx, ?_⟩
  simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg] using hh

open Manifold MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- Every sufficiently small difference of a compact pair test lifts to a literal
original Dirichlet energy test. The step allowance is derived from the chart. -/
theorem energy_test (μ : Measure M) (c : M) (b : Module.Basis (Fin 2) ℝ E)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hU : tsupport φ ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
      ∃ t : DirichletEnergySeminorm.Test I μ,
        DirichletEnergySeminorm.fn I μ t =
          ChartPush.chartPush I c (quotient φ v h ∘ BasisPairJacobian.toPair b) := by
  have ho := (BasisPairJacobian.toPair b).toHomeomorph.isOpenMap
    _ (ChartBridge.isOpen_chartU' I c)
  obtain ⟨δ, hδ, hd⟩ := small_displacement hφ hc ho hU
  refine ⟨δ, hδ, ?_⟩
  intro v h hh
  obtain ⟨hr, hk, hs⟩ := hd v h hh
  obtain ⟨t, ht, _⟩ := EnergyPairTest.exists_test I μ c b (quotient φ v h) hr hk hs
  exact ⟨t, ht⟩

end SteklovLean.PlaneDifferenceTest

/-- info: 'SteklovLean.PlaneDifferenceTest.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.regular

/-- info: 'SteklovLean.PlaneDifferenceTest.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.support

/-- info: 'SteklovLean.PlaneDifferenceTest.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.compact

/-- info: 'SteklovLean.PlaneDifferenceTest.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.admissible

/-- info: 'SteklovLean.PlaneDifferenceTest.small_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.small_displacement

/-- info: 'SteklovLean.PlaneDifferenceTest.energy_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceTest.energy_test
