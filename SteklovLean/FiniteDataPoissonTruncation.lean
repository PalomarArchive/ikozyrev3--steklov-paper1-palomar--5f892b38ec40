module

public import SteklovLean.FullChartPoissonFiniteFamilyEstimate

@[expose] public section

/-!
# Simultaneous Fourier truncation of finite boundary data

This module packages the componentwise symmetric Fourier truncation as an element of the genuine
finite `PiLp` boundary-data space and proves convergence in its norm.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace SteklovLean.FiniteDataPoissonTruncation

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis ProductCollarH32PoissonApproximation

/-- Componentwise symmetric Fourier truncation in the full finite `H³/²` data space. -/
def poissonTruncData {r : ℕ} (g : Data r (3 / 2)) (N : ℕ) : Data r (3 / 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit (3 / 2))).symm
      (fun i ↦ poissonTrunc (g i) N)

@[simp] theorem poissonTruncData_apply {r : ℕ} (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) :
    poissonTruncData g N i = poissonTrunc (g i) N := by
  rw [poissonTruncData, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]

/-- Finite componentwise Fourier truncations converge in the genuine `PiLp` norm. -/
theorem tendsto_poissonTruncData {r : ℕ} (g : Data r (3 / 2)) :
    Tendsto (poissonTruncData g) atTop (𝓝 g) := by
  let T := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit (3 / 2))
  have hpi : Tendsto (fun N i ↦ poissonTrunc (T g i) N) atTop
      (𝓝 (T g)) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_poissonTrunc (T g i)
  have h := T.symm.continuous.continuousAt.tendsto.comp hpi
  have h' : Tendsto (T.symm ∘ fun N i ↦ poissonTrunc (T g i) N) atTop
      (𝓝 g) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have heq : (T.symm ∘ fun N i ↦ poissonTrunc (T g i) N) = poissonTruncData g := by
    funext N
    apply T.injective
    funext i
    change T (T.symm (fun j ↦ poissonTrunc (T g j) N)) i =
      T (T.symm (fun j ↦ poissonTrunc (g j) N)) i
    rw [T.apply_symm_apply, T.apply_symm_apply]
    exact congrArg (fun q ↦ poissonTrunc q N)
      (PiLp.continuousLinearEquiv_apply 2 ℝ _ g i)
  rwa [heq] at h'

/-- The norm of the omitted full finite boundary datum tends to zero. -/
theorem tendsto_norm_sub_poissonTruncData {r : ℕ} (g : Data r (3 / 2)) :
    Tendsto (fun N ↦ ‖g - poissonTruncData g N‖) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ ↦ g) atTop (𝓝 g) := tendsto_const_nhds
  simpa using (hc.sub (tendsto_poissonTruncData g)).norm

/-- Once a datum is truncated at `N`, applying any larger symmetric frequency window leaves it
unchanged. -/
theorem poissonTrunc_poissonTrunc_of_le {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
    (f : ActualBoundarySobolevScale.B32 κ) {N L : ℕ} (hNL : N ≤ L) :
    poissonTrunc (poissonTrunc f N) L = poissonTrunc f N := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  rw [poissonTrunc_coeff, poissonTrunc_coeff]
  by_cases hpN : p ∈ DenseI32FiniteTruncation.boxSet (κ := κ) N
  · have hpL : p ∈ DenseI32FiniteTruncation.boxSet (κ := κ) L := by
      have hNLz : (N : ℤ) ≤ (L : ℤ) := by exact_mod_cast hNL
      rw [DenseI32FiniteTruncation.mem_boxSet, Finset.mem_Icc] at hpN ⊢
      omega
    simp only [if_pos hpN, if_pos hpL]
  · simp [hpN]

/-- The simultaneous finite-data truncation has the same nesting property. -/
theorem poissonTruncData_poissonTruncData_of_le {r : ℕ}
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) :
    poissonTruncData (poissonTruncData g N) L = poissonTruncData g N := by
  apply PiLp.ext
  intro i
  rw [poissonTruncData_apply, poissonTruncData_apply]
  exact poissonTrunc_poissonTrunc_of_le (g i) hNL

end SteklovLean.FiniteDataPoissonTruncation

section AxiomCheck

/-- info: 'SteklovLean.FiniteDataPoissonTruncation.tendsto_poissonTruncData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteDataPoissonTruncation.tendsto_poissonTruncData

/-- info: 'SteklovLean.FiniteDataPoissonTruncation.tendsto_norm_sub_poissonTruncData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteDataPoissonTruncation.tendsto_norm_sub_poissonTruncData

/-- info: 'SteklovLean.FiniteDataPoissonTruncation.poissonTrunc_poissonTrunc_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteDataPoissonTruncation.poissonTrunc_poissonTrunc_of_le

/-- info: 'SteklovLean.FiniteDataPoissonTruncation.poissonTruncData_poissonTruncData_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteDataPoissonTruncation.poissonTruncData_poissonTruncData_of_le

end AxiomCheck
