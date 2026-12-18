module

public import SteklovLean.FullChartBoundaryPartition
public import SteklovLean.ContGrad

@[expose] public section

/-! # Actual finite localization of physical tests
A finite family of the original open patch regions covering the test support
constructs a smooth partition and supported C1 tests whose sum is exactly the
original function. The old intrinsic gradient respects that finite sum.
-/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.FullChartFinitePhysicalTests
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (C : CountableChartCover (M := M) I)

/-- The cover of the physical test support constructs the local tests;
no partition or reconstruction identity is assumed as analytic input. -/
theorem exists_localized_tests {r : ℕ} (P : Fin r → Patch I C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) :
    ∃ ψ : Fin r → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (ψ i) ∧ tsupport (ψ i) ⊆ (P i).core) ∧
      ∀ p, ∑ i, ψ i p = f p := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨weights, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_tsupport f) (fun i ↦ (P i).region) (fun i ↦ (P i).open_region)
      (fun p hp ↦ mem_iUnion.mpr (hcover p hp))
  refine ⟨fun i p ↦ weights i p * f p, ?_, ?_⟩
  · intro i
    refine ⟨((weights i).contMDiff.of_le (by norm_num)).mul hf, ?_⟩
    exact tsupport_mul_subset_left.trans ((hw i).trans (P i).region_subset_core)
  · intro p
    rw [← Finset.sum_mul]
    by_cases hp : p ∈ tsupport f
    · have hone : ∑ i, weights i p = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using weights.sum_eq_one hp
      rw [hone, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]

/-- The same localization records the factorization by `f`, hence preserves
every prescribed zero of `f`, in particular its physical boundary values. -/
theorem exists_localized_tests_zero_of_zero {r : ℕ} (P : Fin r → Patch I C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) :
    ∃ ψ : Fin r → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (ψ i) ∧ tsupport (ψ i) ⊆ (P i).core) ∧
      (∀ p, ∑ i, ψ i p = f p) ∧
      ∀ i p, f p = 0 → ψ i p = 0 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨weights, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_tsupport f) (fun i ↦ (P i).region) (fun i ↦ (P i).open_region)
      (fun p hp ↦ mem_iUnion.mpr (hcover p hp))
  refine ⟨fun i p ↦ weights i p * f p, ?_, ?_, ?_⟩
  · intro i
    refine ⟨((weights i).contMDiff.of_le (by norm_num)).mul hf, ?_⟩
    exact tsupport_mul_subset_left.trans ((hw i).trans (P i).region_subset_core)
  · intro p
    rw [← Finset.sum_mul]
    by_cases hp : p ∈ tsupport f
    · have hone : ∑ i, weights i p = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using weights.sum_eq_one hp
      rw [hone, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  · intro i p hp
    simp only [hp, mul_zero]

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

omit [T2Space M] [SecondCountableTopology M] in
/-- Finite addition of differentiable physical functions commutes with
the original intrinsic gradient. This identifies all partition contributions. -/
theorem grad_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, MDifferentiable I 𝓘(ℝ, ℝ) (f i)) (p : M) :
    ContGrad.grad I (∑ i ∈ s, f i) p = ∑ i ∈ s, ContGrad.grad I (f i) p := by
  classical
  have h (t : Finset ι) : MDifferentiable I 𝓘(ℝ, ℝ) (∑ i ∈ t, f i) ∧
      ContGrad.grad I (∑ i ∈ t, f i) p = ∑ i ∈ t, ContGrad.grad I (f i) p := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Pi.zero_def]
      exact ⟨mdifferentiable_const, ContGrad.grad_const I 0 p⟩
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      rw [ContGrad.grad_add I (hf i) ih.1 p, ih.2]
  exact (h s).2

end SteklovLean.FullChartFinitePhysicalTests

/-- info: 'SteklovLean.FullChartFinitePhysicalTests.exists_localized_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePhysicalTests.exists_localized_tests

/-- info: 'SteklovLean.FullChartFinitePhysicalTests.exists_localized_tests_zero_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePhysicalTests.exists_localized_tests_zero_of_zero

/-- info: 'SteklovLean.FullChartFinitePhysicalTests.grad_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFinitePhysicalTests.grad_sum
