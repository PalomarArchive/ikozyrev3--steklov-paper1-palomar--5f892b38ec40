module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.AllDirections
public import SteklovLean.CompactReturn

@[expose] public section

/-!
# Finite collar W22 approximation contract

This file is the transport/gluing step after the Euclidean finite-family second-order
Meyers--Serrin theorem.  It keeps the genuinely geometric input visible: extension by zero of
partition pieces, domination of chart measures by Haar measure, and bounded connection
coefficients.  It does not assume a density theorem.

The exact residual to an intrinsic compact-collar `Dense` theorem is now a geometric constructor
for `FiniteCollarW22ChartContract` (partition multiplication/extension, Riemannian Jacobian bounds,
and bounded chart Christoffel symbols), followed by identification of the assembled finite chart
seminorm with `InvariantCompactCollarT`'s intrinsic gradient/Hessian graph norm.  No further
Euclidean smoothing or finite-family choice remains.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.FiniteCollarW22Approximation

open SteklovLean SteklovLean.WeakDeriv SteklovLean.ClosableManifold
open SteklovLean.ChartPush SteklovLean.AllDirections

section ErrorBounds

variable {E : Type*} [MeasurableSpace E] {nu : Measure E}

/-- The error in the connection-corrected `(i,j)` coefficient. -/
def correctedSecondError {ι : Type*} [Fintype ι]
    (Gamma : ι → ι → ι → E → ℝ) (firstError : ι → E → ℝ)
    (rawSecondError : ι → ι → E → ℝ) (i j : ι) : E → ℝ :=
  rawSecondError i j - ∑ k, fun x => Gamma i j k x * firstError k x

/-- Multiplication by a bounded scalar coefficient is bounded on `L²`. -/
theorem eLpNorm_mul_le_of_abs_le {a e : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ x, |a x| ≤ C)
    (hm : AEStronglyMeasurable (fun x => a x * e x) nu) :
    eLpNorm (fun x => a x * e x) 2 nu ≤ ENNReal.ofReal C * eLpNorm e 2 nu := by
  calc
    eLpNorm (fun x => a x * e x) 2 nu
        ≤ eLpNorm (fun x => C * e x) 2 nu := by
          apply eLpNorm_mono hm
          intro x
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (ha x) (abs_nonneg _)
    _ = ENNReal.ofReal C * eLpNorm e 2 nu := by
      rw [show (fun x => C * e x) = C • e by rfl, eLpNorm_const_smul]
      simp [Real.enorm_eq_ofReal hC]

/-- The raw-second plus bounded-Christoffel-times-first estimate. -/
theorem eLpNorm_correctedSecondError_le {ι : Type*} [Fintype ι]
    (Gamma : ι → ι → ι → E → ℝ) (firstError : ι → E → ℝ)
    (rawSecondError : ι → ι → E → ℝ) (i j : ι) {C : ℝ} (hC : 0 ≤ C)
    (hGamma : ∀ k x, |Gamma i j k x| ≤ C)
    (hraw : AEStronglyMeasurable (rawSecondError i j) nu)
    (hfirst : ∀ k, AEStronglyMeasurable (firstError k) nu)
    (hGammaMeas : ∀ k, AEStronglyMeasurable (Gamma i j k) nu) :
    eLpNorm (correctedSecondError Gamma firstError rawSecondError i j) 2 nu ≤
      eLpNorm (rawSecondError i j) 2 nu +
        ENNReal.ofReal C * ∑ k, eLpNorm (firstError k) 2 nu := by
  classical
  unfold correctedSecondError
  calc
    eLpNorm (rawSecondError i j - ∑ k, fun x => Gamma i j k x * firstError k x) 2 nu
        ≤ eLpNorm (rawSecondError i j) 2 nu +
            eLpNorm (∑ k, fun x => Gamma i j k x * firstError k x) 2 nu :=
          eLpNorm_sub_le one_le_two
    _ ≤ eLpNorm (rawSecondError i j) 2 nu +
          ∑ k, eLpNorm (fun x => Gamma i j k x * firstError k x) 2 nu := by
          gcongr
          exact eLpNorm_sum_le one_le_two
    _ ≤ eLpNorm (rawSecondError i j) 2 nu +
          ∑ k, ENNReal.ofReal C * eLpNorm (firstError k) 2 nu := by
          gcongr with k
          exact eLpNorm_mul_le_of_abs_le hC (hGamma k) ((hGammaMeas k).mul (hfirst k))
    _ = eLpNorm (rawSecondError i j) 2 nu +
          ENNReal.ofReal C * ∑ k, eLpNorm (firstError k) 2 nu := by
          rw [Finset.mul_sum]

end ErrorBounds

section FiniteAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (f : M → ℝ)

/--
The minimal explicit contract between a compact collar construction and the analytic theorem.

The actual partition pieces are `chi a * f`; their `chartRep`s are extension by zero.  The fields
`weak_first` and `weak_second` are the local extension/product-rule obligations, while
`value_measure_le`, `first_measure_le`, and `second_measure_le` are precisely the Jacobian/weight
domination obligations.  No density assertion occurs among the fields.
-/
structure FiniteCollarW22ChartContract where
  centre : κ → M
  chi : κ → M → ℝ
  S : κ → Set E
  K : κ → Set E
  S_compact : ∀ a, IsCompact (S a)
  S_subset_interior_K : ∀ a, S a ⊆ interior (K a)
  K_subset_chartU : ∀ a, K a ⊆ chartU I (centre a)
  partition_on_support : ∀ p ∈ tsupport f, ∑ a, chi a p = 1
  piece_zero_off : ∀ a p,
    p ∉ (extChartAt I (centre a)).symm '' S a → chi a p * f p = 0
  first : κ → ι → E → ℝ
  rawSecond : κ → ι → ι → E → ℝ
  value_memLp : ∀ a, MemLp (chartRep I (centre a) (fun p => chi a p * f p)) 2 mu
  first_memLp : ∀ a i, MemLp (first a i) 2 mu
  rawSecond_memLp : ∀ a i j, MemLp (rawSecond a i j) 2 mu
  weak_first : ∀ a i, HasWeakLineDerivAt mu
    (chartRep I (centre a) (fun p => chi a p * f p)) (first a i) (b i)
  weak_second : ∀ a i j, HasWeakLineDerivAt mu (first a i) (rawSecond a i j) (b j)
  valueMeasure : κ → Measure E
  firstMeasure : κ → ι → Measure E
  secondMeasure : κ → ι → ι → Measure E
  valueConstant : κ → ℝ≥0∞
  firstConstant : κ → ι → ℝ≥0∞
  secondConstant : κ → ι → ι → ℝ≥0∞
  value_measure_le : ∀ a, valueMeasure a ≤ valueConstant a • mu
  first_measure_le : ∀ a i, firstMeasure a i ≤ firstConstant a i • mu
  second_measure_le : ∀ a i j, secondMeasure a i j ≤ secondConstant a i j • mu
  second_measure_le_first : ∀ a i j k, secondMeasure a i j ≤ firstMeasure a k
  Gamma : κ → ι → ι → ι → E → ℝ
  GammaBound : κ → ℝ
  GammaBound_nonneg : ∀ a, 0 ≤ GammaBound a
  Gamma_bound : ∀ a i j k x, |Gamma a i j k x| ≤ GammaBound a
  Gamma_measurable : ∀ a i j k, AEStronglyMeasurable (Gamma a i j k) (secondMeasure a i j)

variable (D : FiniteCollarW22ChartContract (ι := ι) (κ := κ) I mu b f)

/-- The first-coordinate error of a chart approximant. -/
def firstError (w : E → ℝ) (a : κ) (i : ι) : E → ℝ :=
  (fun x => fderiv ℝ w x (b i)) - D.first a i

/-- The raw ordered second-coordinate error of a chart approximant. -/
def rawSecondError (w : E → ℝ) (a : κ) (i j : ι) : E → ℝ :=
  (fun x => fderiv ℝ (fun y => fderiv ℝ w y (b i)) x (b j)) - D.rawSecond a i j

/-- The local Hessian error after the connection correction `D² - Gamma * D`. -/
def chartHessianError (w : E → ℝ) (a : κ) (i j : ι) : E → ℝ :=
  correctedSecondError (D.Gamma a)
    (firstError (I := I) (mu := mu) (f := f) b D w a)
    (rawSecondError (I := I) (mu := mu) (f := f) b D w a) i j

set_option linter.unusedSectionVars false in
/-- The partition identity on the collar, including points off `tsupport f`. -/
theorem partition_decomposition :
    f = ∑ a, fun p => D.chi a p * f p := by
  funext p
  rw [Finset.sum_apply]
  by_cases hp : p ∈ tsupport f
  · rw [← Finset.sum_mul, D.partition_on_support p hp, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hp]
    simp

/--
Finite compact-collar assembly with one scalar mollification per chart controlling simultaneously
the value, every first direction, and every ordered second-direction pair.

The returned manifold function is the finite sum of the actual `chartPush`es.  The last estimate
is the connection-corrected Hessian estimate in the dominated chart measure; in particular the
Christoffel correction is not hidden in a density premise.
-/
theorem exists_smooth_finite_collar_assembly
    {eps : ℝ} (heps : 0 < eps) :
    ∃ w : κ → E → ℝ,
      (∀ a, ContDiff ℝ ∞ (w a) ∧ HasCompactSupport (w a) ∧ tsupport (w a) ⊆ D.K a) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (∑ a, chartPush I (D.centre a) (w a)) ∧
      HasCompactSupport (∑ a, chartPush I (D.centre a) (w a)) ∧
      f = ∑ a, (fun p => D.chi a p * f p) ∧
      ∀ a,
        eLpNorm (w a - chartRep I (D.centre a) (fun p => D.chi a p * f p)) 2
            (D.valueMeasure a) ≤
          D.valueConstant a ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps ∧
        (∀ i, eLpNorm (firstError (I := I) (mu := mu) (f := f) b D (w a) a i) 2
            (D.firstMeasure a i) ≤
          D.firstConstant a i ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps) ∧
        (∀ i j, eLpNorm (rawSecondError (I := I) (mu := mu) (f := f) b D (w a) a i j) 2
            (D.secondMeasure a i j) ≤
          D.secondConstant a i j ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps) ∧
        ∀ i j, eLpNorm (chartHessianError (I := I) (mu := mu) (f := f) b D (w a) a i j) 2
            (D.secondMeasure a i j) ≤
          D.secondConstant a i j ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps +
            ENNReal.ofReal (D.GammaBound a) *
              ∑ k, D.firstConstant a k ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps := by
  classical
  have hS_chart (a : κ) : D.S a ⊆ chartU I (D.centre a) :=
    (D.S_subset_interior_K a).trans (interior_subset.trans (D.K_subset_chartU a))
  have hcs (a : κ) :
      HasCompactSupport (chartRep I (D.centre a) (fun p => D.chi a p * f p)) :=
    SteklovLean.ChartBridge.hasCompactSupport_chartRep I (D.centre a)
      (D.S_compact a) (hS_chart a)
      (D.piece_zero_off a)
  have hsub (a : κ) :
      tsupport (chartRep I (D.centre a) (fun p => D.chi a p * f p)) ⊆ interior (D.K a) :=
    (SteklovLean.ChartBridge.tsupport_chartRep_subset I (D.centre a)
      (D.S_compact a) (hS_chart a)
      (D.piece_zero_off a)).trans (D.S_subset_interior_K a)
  choose w hwSmooth hwCompact hwSub hwValue hwFirst hwSecond using fun a =>
    SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakSecondDeriv_forall_of_measure_le_smul
      (μ := mu) (ι := ι) (ν₀ := D.valueMeasure a) (ν₁ := D.firstMeasure a)
      (ν₂ := D.secondMeasure a) (c₀ := D.valueConstant a) (c₁ := D.firstConstant a)
      (c₂ := D.secondConstant a) isOpen_interior (D.value_memLp a) (D.first_memLp a)
      (D.rawSecond_memLp a) (D.weak_first a) (D.weak_second a) (hcs a) (hsub a)
      (D.value_measure_le a) (D.first_measure_le a) (D.second_measure_le a) heps
  have hwSubK (a : κ) : tsupport (w a) ⊆ D.K a := (hwSub a).trans interior_subset
  have hwSubChart (a : κ) : tsupport (w a) ⊆ chartU I (D.centre a) :=
    (hwSubK a).trans (D.K_subset_chartU a)
  have hpushSmooth (a : κ) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartPush I (D.centre a) (w a)) :=
    contMDiff_chartPush_of_chartU I (D.centre a) (hwSmooth a) (hwCompact a) (hwSubChart a)
  have hpushCompact (a : κ) : HasCompactSupport (chartPush I (D.centre a) (w a)) :=
    hasCompactSupport_chartPush_of_chartU I (hwCompact a) (hwSubChart a)
  refine ⟨w, fun a => ⟨hwSmooth a, hwCompact a, hwSubK a⟩,
    SteklovLean.SumStep.contMDiff_finset_sum I hpushSmooth Finset.univ,
    SteklovLean.SumStep.hasCompactSupport_finset_sum hpushCompact Finset.univ,
    partition_decomposition (I := I) (mu := mu) (b := b) f D, ?_⟩
  intro a
  refine ⟨hwValue a, hwFirst a, hwSecond a, ?_⟩
  intro i j
  let FE : ι → E → ℝ := firstError (I := I) (mu := mu) (f := f) b D (w a) a
  let RE : ι → ι → E → ℝ := rawSecondError (I := I) (mu := mu) (f := f) b D (w a) a
  have hac : D.secondMeasure a i j ≪ mu :=
    Measure.absolutelyContinuous_of_le_smul (D.second_measure_le a i j)
  have hFEmeas (k : ι) : AEStronglyMeasurable (FE k) (D.secondMeasure a i j) := by
    apply AEStronglyMeasurable.sub
    · exact (EuclideanClosable.contDiff_fderiv_apply (hwSmooth a) (b k)).continuous.aestronglyMeasurable
    · exact (D.first_memLp a k).aestronglyMeasurable.mono_ac hac
  have hREmeas : AEStronglyMeasurable (RE i j) (D.secondMeasure a i j) := by
    apply AEStronglyMeasurable.sub
    · exact (EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply (hwSmooth a) (b i)) (b j)).continuous.aestronglyMeasurable
    · exact (D.rawSecond_memLp a i j).aestronglyMeasurable.mono_ac hac
  calc
    eLpNorm (chartHessianError (I := I) (mu := mu) (f := f) b D (w a) a i j) 2
        (D.secondMeasure a i j)
        ≤ eLpNorm (RE i j) 2 (D.secondMeasure a i j) +
            ENNReal.ofReal (D.GammaBound a) *
              ∑ k, eLpNorm (FE k) 2 (D.secondMeasure a i j) := by
          exact eLpNorm_correctedSecondError_le (D.Gamma a) FE RE i j
            (D.GammaBound_nonneg a) (D.Gamma_bound a i j) hREmeas hFEmeas
            (D.Gamma_measurable a i j)
    _ ≤ D.secondConstant a i j ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps +
          ENNReal.ofReal (D.GammaBound a) *
            ∑ k, D.firstConstant a k ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal eps := by
      gcongr
      · exact hwSecond a i j
      · exact (eLpNorm_mono_measure _ (D.second_measure_le_first a i j k)).trans (hwFirst a k)

end FiniteAtlas

end SteklovLean.FiniteCollarW22Approximation

section AxiomCheck
/-- info: 'SteklovLean.FiniteCollarW22Approximation.eLpNorm_mul_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCollarW22Approximation.eLpNorm_mul_le_of_abs_le
/-- info: 'SteklovLean.FiniteCollarW22Approximation.eLpNorm_correctedSecondError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCollarW22Approximation.eLpNorm_correctedSecondError_le
/-- info: 'SteklovLean.FiniteCollarW22Approximation.partition_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCollarW22Approximation.partition_decomposition
/-- info: 'SteklovLean.FiniteCollarW22Approximation.exists_smooth_finite_collar_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCollarW22Approximation.exists_smooth_finite_collar_assembly
end AxiomCheck
