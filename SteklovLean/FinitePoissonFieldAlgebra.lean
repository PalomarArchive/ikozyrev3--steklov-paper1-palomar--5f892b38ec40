module

public import SteklovLean.FiniteDataPoissonTruncation

@[expose] public section

/-! # Algebra of finite Poisson representatives -/

noncomputable section

open Manifold
open scoped BigOperators Manifold ContDiff

namespace SteklovLean.FinitePoissonFieldAlgebra

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis ProductCollarFinitePoissonField
open ProductCollarPoissonCutoff FullChartH32PoissonApproximation
open FullChartH32PoissonChartPush FullChartH32PoissonPlateauPush
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open DenseI32FiniteTruncation ProductCollarH32PoissonApproximation

theorem poissonCoeff_sub {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ]
    (f g : B32 κ) (k : κ) (n : ℤ) (t : ℝ) :
    poissonCoeff (f - g) k n t = poissonCoeff f k n t - poissonCoeff g k n t := by
  rw [sub_eq_add_neg, poissonCoeff_add, show (-g) = (-1 : ℝ) • g from (neg_one_smul ℝ g).symm,
    poissonCoeff_smul]
  simp only [Complex.real_smul, neg_smul, one_smul]
  rfl

theorem finitePoissonRealPlaneField_sub {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ]
    (f g : B32 κ) (k : κ) (N : ℕ) :
    finitePoissonRealPlaneField (f - g) k N =
      finitePoissonRealPlaneField f k N - finitePoissonRealPlaneField g k N := by
  funext p
  unfold finitePoissonRealPlaneField finitePoissonPlaneField
  change (∑ n ∈ frequencyWindow N,
      poissonCoeff (f - g) k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))).re =
    (∑ n ∈ frequencyWindow N,
      poissonCoeff f k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))).re -
    (∑ n ∈ frequencyWindow N,
      poissonCoeff g k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))).re
  have hsum : (∑ n ∈ frequencyWindow N,
      poissonCoeff (f - g) k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))) =
      (∑ n ∈ frequencyWindow N,
        poissonCoeff f k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))) -
      ∑ n ∈ frequencyWindow N,
        poissonCoeff g k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [poissonCoeff_sub]
    ring
  rw [hsum]
  exact Complex.reCLM.map_sub _ _

theorem finitePoissonRealPlaneField_poissonTrunc_of_le
    {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
    (f : B32 κ) (k : κ) {N L : ℕ} (hNL : N ≤ L) :
    finitePoissonRealPlaneField (poissonTrunc f N) k L =
      finitePoissonRealPlaneField f k N := by
  funext p
  apply congrArg Complex.re
  unfold finitePoissonPlaneField
  have hsub : frequencyWindow N ⊆ frequencyWindow L := by
    intro n hn
    rw [frequencyWindow, Finset.mem_Icc] at hn ⊢
    have hNLz : (N : ℤ) ≤ (L : ℤ) := by exact_mod_cast hNL
    omega
  calc
    (∑ n ∈ frequencyWindow L,
        poissonCoeff (poissonTrunc f N) k n p.1 *
          Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))) =
      ∑ n ∈ frequencyWindow N,
        poissonCoeff (poissonTrunc f N) k n p.1 *
          Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ)) := by
      symm
      apply Finset.sum_subset hsub
      intro n hnL hnN
      have hbox : (k, n) ∉ boxSet (κ := κ) N := by
        intro hb
        apply hnN
        simpa only [frequencyWindow, mem_boxSet, Finset.mem_Icc] using hb
      unfold poissonCoeff poissonMode
      rw [poissonTrunc_coeff]
      simp [hbox]
    _ = ∑ n ∈ frequencyWindow N,
        poissonCoeff f k n p.1 *
          Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hbox : (k, n) ∈ boxSet (κ := κ) N := by
        simpa only [frequencyWindow, mem_boxSet, Finset.mem_Icc] using hn
      unfold poissonCoeff poissonMode
      rw [poissonTrunc_coeff]
      simp only [if_pos hbox]

theorem localFinitePoissonField_sub {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g h : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localFinitePoissonField ha (g - h) N i =
      localFinitePoissonField ha g N i - localFinitePoissonField ha h N i := by
  funext p
  unfold localFinitePoissonField cutoffPoissonRealPlaneField
  rw [show (g - h) i = g i - h i by rfl, finitePoissonRealPlaneField_sub]
  simp only [Pi.sub_apply]
  ring

theorem localFinitePoissonField_poissonTruncData_of_le
    {r : ℕ} {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    {N L : ℕ} (hNL : N ≤ L) (i : Fin r) :
    localFinitePoissonField ha (FiniteDataPoissonTruncation.poissonTruncData g N) L i =
      localFinitePoissonField ha g N i := by
  funext p
  unfold localFinitePoissonField cutoffPoissonRealPlaneField
  rw [FiniteDataPoissonTruncation.poissonTruncData_apply,
    finitePoissonRealPlaneField_poissonTrunc_of_le _ _ hNL]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

/-- The complete plateau-supported surface representative is linear in the finite boundary
datum at each fixed truncation. -/
theorem surfacePlateauLocalPoisson_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g h : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    surfacePlateauLocalPoisson e C P Q R ha scale (g - h) N i =
      surfacePlateauLocalPoisson e C P Q R ha scale g N i -
        surfacePlateauLocalPoisson e C P Q R ha scale h N i := by
  funext p
  unfold surfacePlateauLocalPoisson surfaceScaledLocalPoisson
    ambientScaledLocalPoisson ChartPush.chartPush
  rw [localFinitePoissonField_sub]
  simp only [Pi.sub_apply]
  by_cases hp : p ∈ (chartAt (EuclideanHalfSpace 2)
      (C.centres (P i).chartIndex)).source
  · simp only [Set.indicator_of_mem hp]
    ring
  · simp only [Set.indicator_of_notMem hp, mul_zero, sub_self]

/-- Increasing the internal frequency window does not change a surface field whose full datum
was already truncated at the smaller window. -/
theorem surfacePlateauLocalPoisson_poissonTruncData_of_le
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    {N L : ℕ} (hNL : N ≤ L) (i : Fin r) :
    surfacePlateauLocalPoisson e C P Q R ha scale
        (FiniteDataPoissonTruncation.poissonTruncData g N) L i =
      surfacePlateauLocalPoisson e C P Q R ha scale g N i := by
  funext p
  unfold surfacePlateauLocalPoisson surfaceScaledLocalPoisson
    ambientScaledLocalPoisson ChartPush.chartPush
  rw [localFinitePoissonField_poissonTruncData_of_le _ _ hNL]

end SteklovLean.FinitePoissonFieldAlgebra

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonFieldAlgebra.surfacePlateauLocalPoisson_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFieldAlgebra.surfacePlateauLocalPoisson_sub

/-- info: 'SteklovLean.FinitePoissonFieldAlgebra.surfacePlateauLocalPoisson_poissonTruncData_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFieldAlgebra.surfacePlateauLocalPoisson_poissonTruncData_of_le

end AxiomCheck
