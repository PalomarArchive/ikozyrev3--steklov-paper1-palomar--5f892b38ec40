module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.MetricConnection
public import SteklovLean.Contorsion
public import SteklovLean.ConnectionUniqueness
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

@[expose] public section

/-!
# Metric and torsion correction of a supplied tangent connection

On a finite-dimensional `C²` manifold with a `C¹` Riemannian metric, this file specializes the
generic metric correction and finite-dimensional contorsion algebra to the tangent bundle.  Given
a bundled tangent `CovariantDerivative`, it first makes the connection metric-compatible and then
adds the contorsion of its torsion tensor.  The result is metric-compatible and torsion-free.

## Limitations

* A tangent covariant derivative is an explicit input.  This file neither constructs that input nor
  proves compatibility with any chart-local or globally assembled connection.
* The two correction regularity closures are conditional on supplied action-smoothness premises; those premises are not established here.
* This file proves uniqueness only for the action on sections differentiable at the chosen point;
  it does not identify a regular Levi--Civita connection or construct a Hessian.
* No `Paper1AnalyticInput` field is closed or changes status.
-/

open Bundle NormedSpace
open scoped Manifold ContDiff Bundle

noncomputable section

namespace SteklovLean.TangentContorsion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Mathlib's metric-compatibility predicate with the Riemannian tangent-fiber instances fixed
explicitly to avoid the tangent additive/module instance coherence diamond. -/
def TangentMetricCompatible
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  @CovariantDerivative.IsMetricCompatible E inferInstance inferInstance H inferInstance I M
    inferInstance inferInstance E inferInstance inferInstance
    (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance cov inferInstance inferInstance
    inferInstance inferInstance

/-- Specialize the existing half-nonmetricity correction to a supplied tangent connection.

This is only a bundled covariant derivative; no regularity or global-chart compatibility is
asserted. -/
def tangentMetricCorrection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  @SteklovLean.MetricConnection.ofConnection
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance cov

/-- The fixed-instance tangent specialization of the metric-correction action regularity
obligation.  This is a premise interface, not a proof of the differentiated-metric calculation. -/
def TangentMetricCorrectionActionContMDiff
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  @SteklovLean.MetricConnection.CorrectionActionContMDiff
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance n cov

/-- The metric correction of a supplied tangent connection is metric-compatible.

This theorem makes no regularity, uniqueness, Hessian, or Paper 1 claim. -/
theorem tangent_ofConnection_metric
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    TangentMetricCompatible (tangentMetricCorrection cov) := by
  exact @SteklovLean.MetricConnection.ofConnection_isMetricCompatible
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance cov

/-- Metric correction is idempotent on an already metric-compatible supplied tangent connection.
This does not establish that the chart-assembled global connection is metric-compatible. -/
theorem tangentMetricCorrection_eq_self_of_metric
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hmetric : TangentMetricCompatible cov) :
    tangentMetricCorrection cov = cov := by
  exact @SteklovLean.MetricConnection.ofConnection_eq_self_of_isMetricCompatible
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance cov hmetric

/-- An already metric-compatible supplied tangent connection discharges the metric-correction
action premise at every order, because that action is the smooth zero Hom-bundle section.  This
special case does not prove the premise for the chart-assembled global connection. -/
theorem tangentMetricCorrectionActionContMDiff_of_metric
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hmetric : TangentMetricCompatible cov) :
    TangentMetricCorrectionActionContMDiff n cov := by
  exact @SteklovLean.MetricConnection.correctionActionContMDiff_of_isMetricCompatible
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance n cov hmetric

/-- On a Hausdorff smooth manifold, the compiled bump-extension bridge discharges the order-zero
metric-correction action for every `C⁰` tangent connection.  This leaves the separate contorsion
action untouched, so it does not yet give regularity of the final metric-and-torsion correction. -/
theorem tangentMetricCorrectionActionContMDiff_zero_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) :
    TangentMetricCorrectionActionContMDiff 0 cov := by
  exact @SteklovLean.MetricConnection.correctionActionContMDiff_zero_of_smooth
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance cov hcov

/- In the explicit smooth finite-rank setting, the supplied tangent connection also has a C¹
metric-correction action.  This is the tangent specialization of the generic frame-germ bridge. -/
theorem tangentMetricCorrectionActionContMDiff_one_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    [ContMDiffVectorBundle 2 E (fun x : M ↦ TangentSpace I x) I]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1) :
    TangentMetricCorrectionActionContMDiff 1 cov := by
  exact @SteklovLean.MetricConnection.correctionActionContMDiff_one_of_smooth
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance cov hcov

/-- In the metric-compatible special case, metric correction preserves supplied `C^n`
regularity without the unresolved general action-smoothness calculation. -/
theorem tangentMetricCorrection_contMDiffCovariantDerivative_of_metric
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hmetric : TangentMetricCompatible cov) :
    (tangentMetricCorrection cov).ContMDiffCovariantDerivative n := by
  rw [tangentMetricCorrection_eq_self_of_metric cov hmetric]
  exact hcov

/-- The tangent metric correction inherits `C^n` regularity from a supplied connection once the
explicit differentiated-metric action obligation holds. -/
theorem tangentMetricCorrection_contMDiffCovariantDerivative_of_action
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hmetric : TangentMetricCorrectionActionContMDiff n cov) :
    (tangentMetricCorrection cov).ContMDiffCovariantDerivative n := by
  exact @SteklovLean.MetricConnection.ofConnection_contMDiffCovariantDerivative_of_action
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance n cov hcov hmetric

/-- Explicit characterization of the fixed-instance tangent metric-compatibility predicate. -/
theorem tangentMetricCompatible_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    TangentMetricCompatible cov ↔
      ∀ {x : M} {X : (x : M) → TangentSpace I x}
        {σ τ : (x : M) → TangentSpace I x},
        MDiffAt (T% X) x → MDiffAt (T% σ) x → MDiffAt (T% τ) x →
          d% (fun y ↦ inner ℝ (σ y) (τ y)) x (X x) =
            inner ℝ (cov σ x (X x)) (τ x) + inner ℝ (σ x) (cov τ x (X x)) := by
  change @CovariantDerivative.IsMetricCompatible E inferInstance inferInstance H inferInstance I M
      inferInstance inferInstance E inferInstance inferInstance
      (fun x : M ↦ TangentSpace I x) inferInstance
      (fun x ↦
        Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance cov inferInstance inferInstance
      inferInstance inferInstance ↔ _
  exact @CovariantDerivative.isMetricCompatible_iff
    E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    E inferInstance inferInstance (fun x : M ↦ TangentSpace I x) inferInstance
    (fun x ↦
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance cov inferInstance inferInstance
    inferInstance inferInstance inferInstance

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- Adding a tangent-valued one-form changes torsion by precisely its antisymmetric part.
This is the algebraic bridge needed to study torsion regularity after the metric correction; it
does not assert regularity of either the original connection or the added one-form. -/
theorem torsion_addOneForm_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {x : M} {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (cov.addOneForm A).torsion x (X x) (Y x) = cov.torsion x (X x) (Y x) +
      A x (Y x) (X x) - A x (X x) (Y x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbase := cov.torsion_apply hX hY
  have hnew := (cov.addOneForm A).torsion_apply hX hY
  calc
    (cov.addOneForm A).torsion x (X x) (Y x) =
        (cov.addOneForm A) Y x (X x) - (cov.addOneForm A) X x (Y x) -
          VectorField.mlieBracket I X Y x := hnew
    _ = (cov Y x (X x) + A x (Y x) (X x)) -
        (cov X x (Y x) + A x (X x) (Y x)) - VectorField.mlieBracket I X Y x := by
      rfl
    _ = cov.torsion x (X x) (Y x) + A x (Y x) (X x) - A x (X x) (Y x) := by
      rw [hbase]
      module

/-- The torsion left after the metric correction is the original torsion plus the
antisymmetric half-nonmetricity term.  This is an exact algebraic identity, so the remaining
post-metric torsion-regularity problem has explicit base-torsion and differentiated-metric
coordinates; it does not establish regularity of either family. -/
theorem torsion_tangentMetricCorrection_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {x : M} {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (tangentMetricCorrection cov).torsion x (X x) (Y x) = cov.torsion x (X x) (Y x) +
      SteklovLean.MetricConnection.correctionAt cov x (Y x) (X x) -
        SteklovLean.MetricConnection.correctionAt cov x (X x) (Y x) := by
  simpa only [tangentMetricCorrection, SteklovLean.MetricConnection.ofConnection] using
    torsion_addOneForm_apply cov (SteklovLean.MetricConnection.correctionAt cov) hX hY

set_option linter.style.haveILetI false in
/-- Scalar-coordinate form of `torsion_tangentMetricCorrection_apply`.  The two added terms have
the displayed order `(Y,Z,X) - (X,Z,Y)` in `derivMetricTensor`; this is the sign-sensitive input
for reducing the next contorsion regularity premise.  No regularity is inferred here. -/
theorem inner_torsion_tangentMetricCorrection_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {x : M} {X Y Z : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    inner ℝ ((tangentMetricCorrection cov).torsion x (X x) (Y x)) (Z x) =
      inner ℝ (cov.torsion x (X x) (Y x)) (Z x) +
        (2 : ℝ)⁻¹ * cov.derivMetricTensor x (Y x) (Z x) (X x) -
          (2 : ℝ)⁻¹ * cov.derivMetricTensor x (X x) (Z x) (Y x) := by
  rw [torsion_tangentMetricCorrection_apply cov hX hY, inner_sub_left, inner_add_left,
    SteklovLean.MetricConnection.inner_correctionAt,
    SteklovLean.MetricConnection.inner_correctionAt]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- A `C⁰` tangent covariant derivative has a `C⁰` torsion value on globally `C¹` tangent
fields.  This is the elementary connection-and-Lie-bracket part of the order-zero contorsion
bridge; it does not yet reconstruct the full Hom-bundle contorsion action. -/
theorem contMDiff_torsion_apply_zero
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 0
      (T% fun y ↦ cov.torsion y (X y) (Y y)) := by
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] E) y (cov X y) :
        TotalSpace (E →L[ℝ] E) (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using (show ContMDiff I (I.prod 𝓘(ℝ, E)) (0 + 1) (T% X) by
        convert hX using 1; norm_num))
  have hcovY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] E) y (cov Y y) :
        TotalSpace (E →L[ℝ] E) (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using (show ContMDiff I (I.prod 𝓘(ℝ, E)) (0 + 1) (T% Y) by
        convert hY using 1; norm_num))
  have hYX : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% fun y ↦ cov Y y (X y)) :=
    hcovY.clm_bundle_apply (hX.of_le (by norm_num))
  have hXY : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% fun y ↦ cov X y (Y y)) :=
    hcovX.clm_bundle_apply (hY.of_le (by norm_num))
  have hbracket : ContMDiff I (I.prod 𝓘(ℝ, E)) 0
      (T% (VectorField.mlieBracket I X Y)) := by
    letI : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    letI : IsManifold I ((1 : ℕ∞ω) + 1) M :=
      IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    intro x
    exact (hX x).mlieBracket_vectorField (hY x) (by norm_num)
  convert (hYX.sub_section hXY).sub_section hbracket using 1
  funext y
  simp only [Bundle.TotalSpace.mk.injEq]
  constructor
  · trivial
  · exact heq_of_eq (cov.torsion_apply
      ((hX y).mdifferentiableAt (by norm_num))
      ((hY y).mdifferentiableAt (by norm_num)))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- A `C¹` tangent covariant derivative has a `C¹` torsion value on globally `C²` tangent
fields.  The proof combines the connection action with Mathlib's `C²`-to-`C¹` Lie-bracket
theorem.  It is a supplied-connection value theorem only; it does not reconstruct the contorsion
Hom-bundle action or identify a Levi--Civita connection. -/
theorem contMDiff_torsion_apply_one_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1)
    {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% fun y ↦ cov.torsion y (X y) (Y y)) := by
  letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) (1 + 1) (T% X) := by
    convert hX using 1; norm_num
  have hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) (1 + 1) (T% Y) := by
    convert hY using 1; norm_num
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] E) y (cov X y) :
        TotalSpace (E →L[ℝ] E) (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using hX')
  have hcovY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] E) y (cov Y y) :
        TotalSpace (E →L[ℝ] E) (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using hY')
  have hYX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% fun y ↦ cov Y y (X y)) :=
    hcovY.clm_bundle_apply (hX.of_le (by norm_num))
  have hXY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% fun y ↦ cov X y (Y y)) :=
    hcovX.clm_bundle_apply (hY.of_le (by norm_num))
  have hbracket : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (T% (VectorField.mlieBracket I X Y)) := by
    letI : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    intro x
    exact (hX x).mlieBracket_vectorField (hY x) (by norm_num)
  convert (hYX.sub_section hXY).sub_section hbracket using 1
  funext y
  simp only [Bundle.TotalSpace.mk.injEq]
  constructor
  · trivial
  · exact heq_of_eq (cov.torsion_apply
      ((hX y).mdifferentiableAt (by norm_num))
      ((hY y).mdifferentiableAt (by norm_num)))

set_option linter.style.haveILetI false in
/-- Pairing the `C¹` supplied-connection torsion value with a global `C²` tangent field gives a
`C¹` scalar torsion coordinate.  This is still a value-level supplied-connection result; it does
not assemble a contorsion Hom-bundle action. -/
theorem contMDiff_inner_torsion_apply_one
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z)) :
    ContMDiff I 𝓘(ℝ, ℝ) 1
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) := by
  exact @ContMDiff.inner_bundle
    E inferInstance inferInstance H inferInstance I 1 M inferInstance inferInstance
    E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
    (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x)
    inferInstance inferInstance E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    inferInstance (b := id) (v := fun y ↦ cov.torsion y (X y) (Y y)) (w := Z)
    (contMDiff_torsion_apply_one_of_smooth cov hcov hX hY) (hZ.of_le (by norm_num))

set_option linter.style.haveILetI false in
/-- Fixed-instance scalar form of `contMDiff_torsion_apply_zero`.  It pins the tangent
Riemannian fiber structure used by the existing tangent-connection construction. -/
theorem contMDiff_inner_torsion_apply_zero
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Z)) :
    ContMDiff I 𝓘(ℝ, ℝ) 0
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) := by
  exact @ContMDiff.inner_bundle
    E inferInstance inferInstance H inferInstance I 0 M inferInstance inferInstance
    E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
    (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
    (fun x ↦ Bundle.instInnerProductSpaceReal x)
    inferInstance inferInstance E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    inferInstance (b := id) (v := fun y ↦ cov.torsion y (X y) (Y y)) (w := Z)
    (contMDiff_torsion_apply_zero cov hcov hX hY) (hZ.of_le (by norm_num))

/-- A local `C⁰` scalar torsion coordinate follows from globally `C¹` representatives of the
three field germs.  This transports only an eventual equality at the chosen point and does not
assert that an atlas frame is globally regular. -/
theorem contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    {X Y Z X' Y' Z' : Π x : M, TangentSpace I x} {x : M}
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X'))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Y'))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% Z'))
    (hX : ∀ᶠ y in nhds x, X y = X' y)
    (hY : ∀ᶠ y in nhds x, Y y = Y' y)
    (hZ : ∀ᶠ y in nhds x, Z y = Z' y) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 0
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) x := by
  apply (contMDiff_inner_torsion_apply_zero cov hcov hX' hY' hZ').contMDiffAt
    |>.congr_of_eventuallyEq
  filter_upwards [hX, hY, hZ] with y hXy hYy hZy
  simp only [hXy, hYy, hZy]

/- A local `C¹` scalar torsion coordinate is obtained from global `C²` representatives and
eventual equality at the point.  This is the order-one counterpart of the zero-order localization
above and remains a supplied-connection statement. -/
theorem contMDiffAt_inner_torsion_apply_one_of_eventuallyEq
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1)
    {X Y Z X' Y' Z' : Π x : M, TangentSpace I x} {x : M}
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (hX : ∀ᶠ y in nhds x, X y = X' y)
    (hY : ∀ᶠ y in nhds x, Y y = Y' y)
    (hZ : ∀ᶠ y in nhds x, Z y = Z' y) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) x := by
  apply (contMDiff_inner_torsion_apply_one cov hcov hX' hY' hZ').contMDiffAt
    |>.congr_of_eventuallyEq
  filter_upwards [hX, hY, hZ] with y hXy hYy hZy
  simp only [hXy, hYy, hZy]

/-- On the base set of an actual atlas trivialization, every scalar base-torsion coordinate of a
`C⁰` tangent connection is `C⁰`.  The proof uses bump-supported global `C¹` representatives only
as germs of the three frame fields; it says nothing about the torsion after metric correction. -/
theorem contMDiffAt_inner_torsion_frame_coordinate_zero
    [T2Space M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (fb : Module.Basis ι ℝ E)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {x : M} (hx : x ∈ τ.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 0
      (fun y ↦ inner ℝ
        (cov.torsion y (RiemannianGradient.frame τ fb i y)
          (RiemannianGradient.frame τ fb j y))
        (RiemannianGradient.frame τ fb k y)) x := by
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx i with
    ⟨X, hX, hXeq⟩
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx j with
    ⟨Y, hY, hYeq⟩
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx k with
    ⟨Z, hZ, hZeq⟩
  exact contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq cov hcov
    (hX.of_le (by norm_num)) (hY.of_le (by norm_num)) (hZ.of_le (by norm_num))
    hXeq hYeq hZeq

/- On an actual atlas trivialization, the order-one scalar torsion coordinate is locally regular
for a C¹ supplied connection.  The global smooth frame germs are used only to transport the local
atlas values; no global atlas frame or chart-connection regularity is inferred. -/
theorem contMDiffAt_inner_torsion_frame_coordinate_one
    [T2Space M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (fb : Module.Basis ι ℝ E)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1) {x : M} (hx : x ∈ τ.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun y ↦ inner ℝ
        (cov.torsion y (RiemannianGradient.frame τ fb i y)
          (RiemannianGradient.frame τ fb j y))
        (RiemannianGradient.frame τ fb k y)) x := by
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx i with
    ⟨X, hX, hXeq⟩
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx j with
    ⟨Y, hY, hYeq⟩
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω)) τ fb I hx k with
    ⟨Z, hZ, hZeq⟩
  exact contMDiffAt_inner_torsion_apply_one_of_eventuallyEq cov hcov
    (hX.of_le (by norm_num)) (hY.of_le (by norm_num)) (hZ.of_le (by norm_num))
    hXeq hYeq hZeq

/-- Local scalar-coordinate regularity of the torsion after metric correction follows from the
three explicit base torsion and differentiated-metric coordinates in the preceding formula.
The differentiability hypotheses are retained only to use that pointwise formula at every nearby
point; this does not derive any of the three coordinate premises from a regular connection. -/
theorem contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates
    {n : ℕ∞ω} (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : ∀ y, MDiffAt (T% X) y) (hY : ∀ y, MDiffAt (T% Y) y)
    (htorsion : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) x)
    (hmetricYX : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (Y y) (Z y) (X y)) x)
    (hmetricXY : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (X y) (Z y) (Y y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ ((tangentMetricCorrection cov).torsion y (X y) (Y y)) (Z y)) x := by
  have hconst : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun _ : M ↦ (2 : ℝ)⁻¹) x := contMDiffAt_const
  have hsum := (htorsion.add (hconst.smul hmetricYX)).sub (hconst.smul hmetricXY)
  have heq : (fun y ↦ inner ℝ ((tangentMetricCorrection cov).torsion y (X y) (Y y)) (Z y)) =
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y) +
        (2 : ℝ)⁻¹ * cov.derivMetricTensor y (Y y) (Z y) (X y) -
          (2 : ℝ)⁻¹ * cov.derivMetricTensor y (X y) (Z y) (Y y)) := by
    funext y
    exact inner_torsion_tangentMetricCorrection_apply cov (hX y) (hY y)
  rw [heq]
  exact hsum

/-- Neighborhood-local form of the corrected torsion coordinate closure.  Unlike the preceding
convenience theorem, the two differentiability requirements hold only eventually at the point
where regularity is claimed.  This is the exact locality needed for actual trivialization frames. -/
theorem contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually
    {n : ℕ∞ω} (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : ∀ᶠ y in nhds x, MDiffAt (T% X) y) (hY : ∀ᶠ y in nhds x, MDiffAt (T% Y) y)
    (htorsion : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ (cov.torsion y (X y) (Y y)) (Z y)) x)
    (hmetricYX : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (Y y) (Z y) (X y)) x)
    (hmetricXY : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (X y) (Z y) (Y y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ ((tangentMetricCorrection cov).torsion y (X y) (Y y)) (Z y)) x := by
  have hconst : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun _ : M ↦ (2 : ℝ)⁻¹) x := contMDiffAt_const
  have hsum := (htorsion.add (hconst.smul hmetricYX)).sub (hconst.smul hmetricXY)
  apply ContMDiffAt.congr_of_eventuallyEq hsum
  filter_upwards [hX, hY] with y hX hY
  exact inner_torsion_tangentMetricCorrection_apply cov hX hY

section TorsionCorrection

/-- Instantiate the proved generic contorsion in one tangent fiber.

This is a fiberwise algebraic correction only; it carries no connection-regularity conclusion. -/
def tangentContorsionAt
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  exact SteklovLean.Contorsion.contorsionOf (cov.torsion x)

set_option linter.style.haveILetI false in
omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The tangent contorsion action is exactly the standard three-term torsion formula in each
fiber.  This is a pointwise algebraic identity; it does not make the torsion components regular
or turn the correction into a Levi--Civita connection. -/
theorem inner_tangentContorsionAt
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (X Y Z : TangentSpace I x) :
    inner ℝ (tangentContorsionAt cov x Y X) Z = (2 : ℝ)⁻¹ *
      (- inner ℝ (cov.torsion x X Y) Z + inner ℝ (cov.torsion x Y Z) X -
        inner ℝ (cov.torsion x Z X) Y) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  change inner ℝ (SteklovLean.Contorsion.contorsionOf (cov.torsion x) Y X) Z = _
  exact SteklovLean.Contorsion.inner_contorsionOf (cov.torsion x) X Y Z

/-- Add the torsion-cancelling contorsion one-form to a supplied tangent connection.

No regularity or relationship to a chart-assembled connection is asserted. -/
def tangentContorsionCorrection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  cov.addOneForm (tangentContorsionAt cov)

set_option linter.style.haveILetI false in
omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A torsion-free supplied connection has identically zero tangent contorsion correction. -/
theorem tangentContorsionAt_eq_zero_of_torsion_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (htorsion : cov.torsion = 0) (x : M) :
    tangentContorsionAt cov x = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  change SteklovLean.Contorsion.contorsionOf (cov.torsion x) = 0
  rw [htorsion]
  exact SteklovLean.Contorsion.contorsionOf_zero

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Adding contorsion to an already torsion-free supplied connection changes nothing. -/
theorem tangentContorsionCorrection_eq_self_of_torsion_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (htorsion : cov.torsion = 0) :
    tangentContorsionCorrection cov = cov := by
  apply CovariantDerivative.ext
  funext σ x
  simp only [tangentContorsionCorrection, CovariantDerivative.addOneForm]
  rw [tangentContorsionAt_eq_zero_of_torsion_eq_zero cov htorsion]
  simp

set_option linter.style.haveILetI false in
omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The contorsion correction cancels Mathlib's torsion tensor.

This is an algebraic statement for a supplied bundled connection, not a regularity theorem. -/
theorem tangentContorsionCorrection_torsion_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (tangentContorsionCorrection cov).torsion = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  have hT := cov.torsion_apply hX hY
  have hK := SteklovLean.Contorsion.contorsionOf_sub_swap (cov.torsion x)
    (fun U V ↦ cov.torsion_antisymm U V) (X x) (Y x)
  change
    (cov Y x (X x) + tangentContorsionAt cov x (Y x) (X x)) -
        (cov X x (Y x) + tangentContorsionAt cov x (X x) (Y x)) =
      VectorField.mlieBracket I X Y x
  change
    (cov Y x (X x) + SteklovLean.Contorsion.contorsionOf (cov.torsion x) (Y x) (X x)) -
        (cov X x (Y x) + SteklovLean.Contorsion.contorsionOf (cov.torsion x) (X x) (Y x)) =
      VectorField.mlieBracket I X Y x
  calc
    _ = (cov Y x (X x) - cov X x (Y x)) +
          (SteklovLean.Contorsion.contorsionOf (cov.torsion x) (Y x) (X x) -
            SteklovLean.Contorsion.contorsionOf (cov.torsion x) (X x) (Y x)) := by module
    _ = (cov Y x (X x) - cov X x (Y x)) - cov.torsion x (X x) (Y x) := by
      rw [hK]
      module
    _ = VectorField.mlieBracket I X Y x := by
      rw [hT]
      module

set_option linter.style.haveILetI false in
/-- Adding contorsion to a metric-compatible tangent connection preserves metric compatibility.

No uniqueness, smoothness, or Levi--Civita identification follows here. -/
theorem tangentContorsionCorrection_metric
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : TangentMetricCompatible cov) :
    TangentMetricCompatible (tangentContorsionCorrection cov) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [tangentMetricCompatible_iff]
  intro x X σ τ hX hσ hτ
  have hbase := (tangentMetricCompatible_iff cov).mp hcov hX hσ hτ
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  have hskew := SteklovLean.Contorsion.inner_contorsionOf_skew (cov.torsion x)
    (fun U V ↦ cov.torsion_antisymm U V) (X x) (σ x) (τ x)
  change d% (fun y ↦ inner ℝ (σ y) (τ y)) x (X x) =
    inner ℝ (cov σ x (X x) + tangentContorsionAt cov x (σ x) (X x)) (τ x) +
      inner ℝ (σ x) (cov τ x (X x) + tangentContorsionAt cov x (τ x) (X x))
  change d% (fun y ↦ inner ℝ (σ y) (τ y)) x (X x) =
    inner ℝ
        (cov σ x (X x) + SteklovLean.Contorsion.contorsionOf (cov.torsion x) (σ x) (X x))
        (τ x) +
      inner ℝ (σ x)
        (cov τ x (X x) + SteklovLean.Contorsion.contorsionOf (cov.torsion x) (τ x) (X x))
  rw [inner_add_left, inner_add_right]
  linarith

/-- The precise action-regularity obligation for the tangent contorsion correction.

This is a named statement of an analytic obligation; it does not assert that torsion or
contorsion has the displayed regularity. -/
def ContorsionActionContMDiff
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃σ : Π x : M, TangentSpace I x⦄, CMDiff[Set.univ] (n + 1) (T% σ) →
    letI Aσ (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
          ⟨x, tangentContorsionAt cov x (σ x)⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n Aσ

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Local `C^n` reconstruction of the contorsion action on one tangent field from its scalar
coordinates in a Riemannian frame.  This leaves the coordinates as the analytic input: it does
not claim that an arbitrary covariant derivative has regular torsion. -/
theorem contMDiffAt_tangentContorsionAt_apply_of_contMDiff_frame
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    (fb : Module.Basis ι ℝ E) {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {σ : Π x : M, TangentSpace I x} {Y : Π x : M, TangentSpace I x} {x : M}
    (hx : x ∈ τ.baseSet)
    (hframe : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ (RiemannianGradient.frame τ fb i y : TotalSpace E (fun x : M ↦ TangentSpace I x))) x)
    (hcoords : ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
      (fun y i ↦ inner ℝ (tangentContorsionAt cov y (σ y) (Y y))
        (RiemannianGradient.frame τ fb i y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ (tangentContorsionAt cov y (σ y) (Y y) :
        TotalSpace E (fun x : M ↦ TangentSpace I x))) x := by
  apply RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame_manifold τ fb I hx
    (X := fun y ↦ tangentContorsionAt cov y (σ y) (Y y))
    (c := fun y i ↦ inner ℝ (tangentContorsionAt cov y (σ y) (Y y))
      (RiemannianGradient.frame τ fb i y))
  · intro y i
    rfl
  · exact hframe
  · exact hcoords

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- Local Hom-bundle reconstruction for the tangent contorsion action.  It packages only the
finite frame-coordinate calculation required by `ContorsionActionContMDiff`; no regularity of
torsion, no globally smooth frame, and no Levi--Civita claim are inferred. -/
theorem contMDiffAt_tangentContorsionAt_of_contMDiff_frame_coordinates
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E)
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {σ : Π x : M, TangentSpace I x} {x : M} (hx : x ∈ τ.baseSet)
    (hcoords : ∀ j, ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
      (fun y i ↦ inner ℝ (tangentContorsionAt cov y (σ y)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y))
        (RiemannianGradient.frame τ fb i y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] E) y (tangentContorsionAt cov y (σ y)))) x := by
  letI : ContMDiffVectorBundle n E (TangentSpace I) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  apply RiemannianGradient.contMDiffAt_hom_of_contMDiff_apply_frame
    (G := E) (W := TangentSpace I) (gb := tb) I
  intro j
  apply contMDiffAt_tangentContorsionAt_apply_of_contMDiff_frame τ fb cov hx
    (Y := fun y ↦ RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
  · intro i
    exact RiemannianGradient.contMDiffAt_frame_of_mem τ fb I hx i
  · exact hcoords j

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- The contorsion action regularity premise follows from local scalar coordinates in actual
target and tangent frames.  This is a local-to-global reduction of the action premise, not a
proof that those torsion coordinates follow from a supplied connection. -/
theorem contorsionActionContMDiff_of_local_frame_coordinates
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcoords : ∀ ⦃σ : Π x : M, TangentSpace I x⦄,
      CMDiff[Set.univ] (n + 1) (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) (_ : τ.IsLinear ℝ)
        (_ : MemTrivializationAtlas τ) (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E),
        x ∈ τ.baseSet ∧ ∀ j, ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
          (fun y i ↦ inner ℝ (tangentContorsionAt cov y (σ y)
            (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y))
            (RiemannianGradient.frame τ fb i y)) x) :
    ContorsionActionContMDiff n cov := by
  intro σ hσ x
  rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  exact contMDiffAt_tangentContorsionAt_of_contMDiff_frame_coordinates τ fb tb cov hx hcoord

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- The general contorsion action premise follows from the three explicit torsion-coordinate
families in local target and tangent frames.  This uses the pointwise contorsion formula and
regularity closure under linear combinations; it still does not derive those torsion coordinates
from a supplied regular connection. -/
theorem contorsionActionContMDiff_of_local_torsion_coordinates
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcoords : ∀ ⦃σ : Π x : M, TangentSpace I x⦄,
      CMDiff[Set.univ] (n + 1) (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) (_ : τ.IsLinear ℝ)
        (_ : MemTrivializationAtlas τ) (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E),
        x ∈ τ.baseSet ∧ ∀ j,
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y))
              (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y (σ y)
              (RiemannianGradient.frame τ fb i y))
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y))
              (σ y)) x) :
    ContorsionActionContMDiff n cov := by
  apply contorsionActionContMDiff_of_local_frame_coordinates cov
  intro σ hσ x
  rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_⟩
  intro j
  rcases hcoord j with ⟨hXσ, hσZ, hZX⟩
  have hsum := (hXσ.neg.add hσZ).sub hZX
  have hconst : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun _ : M ↦ (2 : ℝ)⁻¹) x := contMDiffAt_const
  have hscaled := hconst.smul hsum
  have heq : (fun y i ↦ inner ℝ (tangentContorsionAt cov y (σ y)
      (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y))
      (RiemannianGradient.frame τ fb i y)) =
      (fun y i ↦ (2 : ℝ)⁻¹ *
        (- inner ℝ (cov.torsion y
          (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y))
          (RiemannianGradient.frame τ fb i y) +
        inner ℝ (cov.torsion y (σ y) (RiemannianGradient.frame τ fb i y))
          (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) -
        inner ℝ (cov.torsion y (RiemannianGradient.frame τ fb i y)
          (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) (σ y))) := by
    funext y i
    exact inner_tangentContorsionAt cov y
      (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y)
      (RiemannianGradient.frame τ fb i y)
  rw [heq]
  change ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
    (fun y i ↦ (2 : ℝ)⁻¹ *
      (- inner ℝ (cov.torsion y
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y))
        (RiemannianGradient.frame τ fb i y) +
      inner ℝ (cov.torsion y (σ y) (RiemannianGradient.frame τ fb i y))
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) -
      inner ℝ (cov.torsion y (RiemannianGradient.frame τ fb i y)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) (σ y))) x at hscaled
  exact hscaled

set_option linter.style.haveILetI false in
/-- On a Hausdorff smooth manifold, the order-zero contorsion action of every `C⁰` supplied
tangent connection is regular.  The three torsion-coordinate families are proved from the
connection and the bump-supported `C¹` germs of the selected atlas frames; no post-metric
connection regularity is used here. -/
theorem contorsionActionContMDiff_zero_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) :
    ContorsionActionContMDiff 0 cov := by
  let _ : IsManifold I (0 + 1) M := by
    norm_num
    infer_instance
  apply contorsionActionContMDiff_of_local_torsion_coordinates (n := 0) cov
  intro σ hσ x
  let τ := trivializationAt E (TangentSpace I) x
  let fb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let tb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% σ) := by
    rw [← contMDiffOn_univ]
    exact hσ
  refine ⟨Fin (Module.finrank ℝ E), Fin (Module.finrank ℝ E), inferInstance, inferInstance,
    inferInstance, inferInstance, τ, inferInstance, inferInstance, fb, tb, hx, ?_⟩
  intro j
  have htarget : ∀ i, ∃ F : Π y : M, TangentSpace I y,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% F) ∧
        ∀ᶠ y in nhds x, RiemannianGradient.frame τ fb i y = F y := fun i ↦
    RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
      τ fb I hx i
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
    (trivializationAt E (TangentSpace I) x) tb I
    (mem_baseSet_trivializationAt E (TangentSpace I) x) j with ⟨T, hT, hTeq⟩
  constructor
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq cov hcov
      (hT.of_le (by norm_num)) hσ' (hF.of_le (by norm_num)) hTeq
      (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq
  constructor
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq cov hcov hσ'
      (hF.of_le (by norm_num)) (hT.of_le (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq hTeq
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq cov hcov
      (hF.of_le (by norm_num)) (hT.of_le (by norm_num)) hσ' hFeq hTeq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

set_option linter.style.haveILetI false in
/-- In the explicit smooth finite-rank setting, a `C¹` supplied tangent connection has a `C¹`
contorsion action.  The proof uses local smooth germs for the actual atlas frames and the scalar
torsion-coordinate reconstruction; it makes no claim about the chart-assembled connection. -/
theorem contorsionActionContMDiff_one_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1) :
    ContorsionActionContMDiff 1 cov := by
  letI : IsManifold I (1 + 1) M := by norm_num; infer_instance
  apply contorsionActionContMDiff_of_local_torsion_coordinates (n := 1) cov
  intro σ hσ x
  let τ := trivializationAt E (TangentSpace I) x
  let fb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let tb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ) := by
    rw [← contMDiffOn_univ]
    convert hσ using 1
    norm_num
  refine ⟨Fin (Module.finrank ℝ E), Fin (Module.finrank ℝ E), inferInstance, inferInstance,
    inferInstance, inferInstance, τ, inferInstance, inferInstance, fb, tb, hx, ?_⟩
  intro j
  have htarget : ∀ i, ∃ F : Π y : M, TangentSpace I y,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% F) ∧
        ∀ᶠ y in nhds x, RiemannianGradient.frame τ fb i y = F y := fun i ↦
    RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
      τ fb I hx i
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
    (trivializationAt E (TangentSpace I) x) tb I
    (mem_baseSet_trivializationAt E (TangentSpace I) x) j with ⟨T, hT, hTeq⟩
  constructor
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_one_of_eventuallyEq cov hcov
      (hT.of_le (by norm_num)) hσ' (hF.of_le (by norm_num)) hTeq
      (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq
  constructor
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_one_of_eventuallyEq cov hcov hσ'
      (hF.of_le (by norm_num)) (hT.of_le (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq hTeq
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    exact contMDiffAt_inner_torsion_apply_one_of_eventuallyEq cov hcov
      (hF.of_le (by norm_num)) (hT.of_le (by norm_num)) hσ' hFeq hTeq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- On a `C^(n+1)` manifold, an atlas tangent frame is differentiable throughout a neighborhood
of a point in its base set as soon as `n` is nonzero.  This is the genuine local geometric input
behind the frame side-conditions in the post-metric torsion calculation; it says nothing about
the regularity of torsion or nonmetricity coordinates. -/
theorem eventually_mdifferentiableAt_tangent_frame_of_mem
    {n : ℕ∞ω} [IsManifold I (n + 1) M] (hn : n ≠ 0)
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (fb : Module.Basis ι ℝ E) {x : M} (hx : x ∈ τ.baseSet)
    (i : ι) :
    ∀ᶠ y in nhds x, MDiffAt (T% (fun z ↦ RiemannianGradient.frame τ fb i z)) y := by
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact (RiemannianGradient.contMDiffAt_frame_of_mem τ fb I hy i).mdifferentiableAt hn

set_option linter.style.haveILetI false in
/-- The contorsion action premise after the metric correction reduces to explicit base torsion
and differentiated-metric coordinates in local target and tangent frames.  The canonical atlas
frames and the tested section are differentiable locally by the displayed nonzero-order
hypothesis; the nine scalar coordinate families remain the analytic input.  This is a reduction
of the analytic premise, not a claim that a regular connection produces those coordinates. -/
theorem contorsionActionContMDiff_tangentMetricCorrection_of_local_base_torsion_metric_coordinates
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hn : n ≠ 0) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcoords : ∀ ⦃σ : Π x : M, TangentSpace I x⦄,
      CMDiff[Set.univ] (n + 1) (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) (_ : τ.IsLinear ℝ)
        (_ : MemTrivializationAtlas τ) (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E),
        x ∈ τ.baseSet ∧ ∀ j,
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y))
              (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (σ y) (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
              (RiemannianGradient.frame τ fb i y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y (σ y) (RiemannianGradient.frame τ fb i y))
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (σ y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
              (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ inner ℝ (cov.torsion y (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y)
              (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (RiemannianGradient.frame τ fb i y) (σ y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x) :
    ContorsionActionContMDiff n (tangentMetricCorrection cov) := by
  apply contorsionActionContMDiff_of_local_torsion_coordinates (tangentMetricCorrection cov)
  intro σ hσ x
  rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  have hσdiff : ∀ᶠ y in nhds x, MDiffAt (T% σ) y := by
    filter_upwards with y
    exact (hσ.contMDiffAt (by simp)).mdifferentiableAt (by simp)
  refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_⟩
  intro j
  rcases hcoord j with ⟨hTσF, hσFT, hTFσ, hσFT', hFTσ, hσTF,
    hFTσ', hTσF', hFσT⟩
  have hT := eventually_mdifferentiableAt_tangent_frame_of_mem hn
    (trivializationAt E (TangentSpace I) x) tb
    (mem_baseSet_trivializationAt E (TangentSpace I) x) j
  have hF : ∀ i, ∀ᶠ y in nhds x,
      MDiffAt (T% (fun z ↦ RiemannianGradient.frame τ fb i z)) y := fun i ↦
    eventually_mdifferentiableAt_tangent_frame_of_mem hn τ fb hx i
  refine ⟨?_, ?_, ?_⟩
  · apply contMDiffAt_pi_space.2
    intro i
    exact contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually cov hT hσdiff
      (contMDiffAt_pi_space.1 hTσF i) (contMDiffAt_pi_space.1 hσFT i)
      (contMDiffAt_pi_space.1 hTFσ i)
  · apply contMDiffAt_pi_space.2
    intro i
    exact contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually cov hσdiff (hF i)
      (contMDiffAt_pi_space.1 hσFT' i) (contMDiffAt_pi_space.1 hFTσ i)
      (contMDiffAt_pi_space.1 hσTF i)
  · apply contMDiffAt_pi_space.2
    intro i
    exact contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually cov (hF i) hT
      (contMDiffAt_pi_space.1 hFTσ' i) (contMDiffAt_pi_space.1 hTσF' i)
      (contMDiffAt_pi_space.1 hFσT i)

set_option linter.style.haveILetI false in
/-- If the base connection is torsion-free, the post-metric-correction contorsion regularity
criterion needs only its six differentiated-metric coordinate families: the three base-torsion
families in the general criterion are identically zero.  This is a genuine reduction of named
analytic premises, not a proof that any particular chart-assembled connection is torsion-free or
that the remaining metric coordinates are regular. -/
theorem contorsionActionContMDiff_tangentMetricCorrection_of_torsion_eq_zero_and_local_metric_coordinates
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hn : n ≠ 0) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (htorsion : cov.torsion = 0)
    (hcoords : ∀ ⦃σ : Π x : M, TangentSpace I x⦄,
      CMDiff[Set.univ] (n + 1) (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) (_ : τ.IsLinear ℝ)
        (_ : MemTrivializationAtlas τ) (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E),
        x ∈ τ.baseSet ∧ ∀ j,
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (σ y)
              (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
              (RiemannianGradient.frame τ fb i y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y
              (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (σ y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
              (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
              (σ y) (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ cov.derivMetricTensor y (RiemannianGradient.frame τ fb i y)
              (σ y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x) :
    ContorsionActionContMDiff n (tangentMetricCorrection cov) := by
  apply contorsionActionContMDiff_tangentMetricCorrection_of_local_base_torsion_metric_coordinates
    hn cov
  intro σ hσ x
  rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
  refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_⟩
  intro j
  rcases hcoord j with ⟨hσFT, hTFσ, hFTσ, hσTF, hTσF, hFσT⟩
  refine ⟨?_, hσFT, hTFσ, ?_, hFTσ, hσTF, ?_, hTσF, hFσT⟩
  · convert (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ι → ℝ)) (n := n)
      (c := (0 : ι → ℝ)) (x := x)) using 1
    ext y i
    simp [htorsion]
  · convert (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ι → ℝ)) (n := n)
      (c := (0 : ι → ℝ)) (x := x)) using 1
    ext y i
    simp [htorsion]
  · convert (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ι → ℝ)) (n := n)
      (c := (0 : ι → ℝ)) (x := x)) using 1
    ext y i
    simp [htorsion]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A torsion-free supplied connection discharges the contorsion action regularity premise at
every order: the correction action is the smooth zero Hom-bundle section. -/
theorem contorsionActionContMDiff_of_torsion_eq_zero
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (htorsion : cov.torsion = 0) :
    ContorsionActionContMDiff n cov := by
  intro σ _
  simp_rw [tangentContorsionAt_eq_zero_of_torsion_eq_zero cov htorsion]
  exact Bundle.contMDiff_zeroSection ℝ
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A torsion-free `C^n` supplied connection stays `C^n` under the vacuous contorsion correction. -/
theorem tangentContorsionCorrection_contMDiffCovariantDerivative_of_torsion_eq_zero
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (htorsion : cov.torsion = 0) :
    (tangentContorsionCorrection cov).ContMDiffCovariantDerivative n := by
  rw [tangentContorsionCorrection_eq_self_of_torsion_eq_zero cov htorsion]
  exact hcov

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A contorsion correction preserves C^n regularity once its action on every C^(n+1) section is C^n. -/
theorem tangentContorsionCorrection_contMDiffCovariantDerivative
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hcorr : ∀ ⦃σ : Π x : M, TangentSpace I x⦄, CMDiff[Set.univ] (n + 1) (T% σ) →
      letI Aσ (x : M) : TotalSpace (E →L[ℝ] E)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨x, tangentContorsionAt cov x (σ x)⟩
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n Aσ) :
    (tangentContorsionCorrection cov).ContMDiffCovariantDerivative n := by
  constructor
  constructor
  intro σ hσ
  simpa only [tangentContorsionCorrection, CovariantDerivative.addOneForm, Pi.add_apply] using
    (hcov.contMDiff.contMDiff hσ).add_section (hcorr hσ).contMDiffOn

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Named-predicate form of `tangentContorsionCorrection_contMDiffCovariantDerivative`.

This is a closure rule only: `ContorsionActionContMDiff` remains an explicit analytic
obligation of every application. -/
theorem tangentContorsionCorrection_contMDiffCovariantDerivative_of_action
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hcorr : ContorsionActionContMDiff n cov) :
    (tangentContorsionCorrection cov).ContMDiffCovariantDerivative n :=
  tangentContorsionCorrection_contMDiffCovariantDerivative n cov hcov hcorr

/-- Correct a supplied tangent connection first metrically and then by contorsion.

The result is only a bundled covariant derivative.  This definition does not assert regularity,
uniqueness, Hessian construction, or compatibility with a global chart construction. -/
def tangentMetricTorsionFreeConnection
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  tangentContorsionCorrection (tangentMetricCorrection cov)

/-- The corrected supplied tangent connection is metric-compatible.

This does not identify it as a regular or unique Levi--Civita connection and closes no Paper 1
field. -/
theorem tangentMetricTorsionFreeConnection_metric
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    TangentMetricCompatible (tangentMetricTorsionFreeConnection cov) := by
  apply tangentContorsionCorrection_metric
  exact tangent_ofConnection_metric cov

/-- The corrected supplied tangent connection is torsion-free.

This is not a regularity, uniqueness, Hessian, global-connection, or Paper 1 field-closure theorem. -/
theorem tangentMetricTorsionFreeConnection_torsion_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (tangentMetricTorsionFreeConnection cov).torsion = 0 := by
  exact tangentContorsionCorrection_torsion_eq_zero (tangentMetricCorrection cov)

set_option linter.style.haveILetI false in
/-- Two metric-compatible torsion-free tangent covariant derivatives agree at a point on every
section differentiable at that point.  This is the genuine connection-level Levi--Civita
uniqueness available in Mathlib's section-action API: it deliberately does not assert literal
equality of the bundled functions on arbitrary nondifferentiable sections. -/
theorem tangentMetricTorsionFree_agree_at
    (cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hmetric : TangentMetricCompatible cov) (hmetric' : TangentMetricCompatible cov')
    (htorsion : cov.torsion = 0) (htorsion' : cov'.torsion = 0)
    {x : M} {σ : (x : M) → TangentSpace I x} (hσ : MDiffAt (T% σ) x) :
    cov σ x = cov' σ x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  let B : TangentSpace I x → TangentSpace I x → TangentSpace I x :=
    fun X Y ↦ (cov.difference cov' x) Y X
  have hdifference : ∀ Y : TangentSpace I x,
      cov.difference cov' x Y = cov (FiberBundle.extend E Y) x -
        cov' (FiberBundle.extend E Y) x := by
    intro Y
    change cov.isCovariantDerivativeOn.difference cov'.isCovariantDerivativeOn x Y = _
    simpa using IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOn
      cov'.isCovariantDerivativeOn (x := x) (hx := Set.mem_univ x)
      (σ := FiberBundle.extend E Y)
      (FiberBundle.mdifferentiableAt_extend I E Y)
  have htorsion_cov : ∀ {X Y : (x : M) → TangentSpace I x} {p : M},
      MDiffAt (T% X) p → MDiffAt (T% Y) p →
        cov Y p (X p) - cov X p (Y p) = VectorField.mlieBracket I X Y p :=
    (CovariantDerivative.torsion_eq_zero_iff cov).mp htorsion
  have htorsion_cov' : ∀ {X Y : (x : M) → TangentSpace I x} {p : M},
      MDiffAt (T% X) p → MDiffAt (T% Y) p →
        cov' Y p (X p) - cov' X p (Y p) = VectorField.mlieBracket I X Y p :=
    (CovariantDerivative.torsion_eq_zero_iff cov').mp htorsion'
  have hsymm : ∀ X Y : TangentSpace I x, B X Y = B Y X := by
    intro X Y
    have hcov := htorsion_cov (X := FiberBundle.extend E X)
      (Y := FiberBundle.extend E Y) (p := x) (FiberBundle.mdifferentiableAt_extend I E X)
      (FiberBundle.mdifferentiableAt_extend I E Y)
    have hcov' := htorsion_cov' (X := FiberBundle.extend E X)
      (Y := FiberBundle.extend E Y) (p := x) (FiberBundle.mdifferentiableAt_extend I E X)
      (FiberBundle.mdifferentiableAt_extend I E Y)
    dsimp [B]
    rw [hdifference, hdifference]
    change cov (FiberBundle.extend E Y) x X - cov' (FiberBundle.extend E Y) x X =
      cov (FiberBundle.extend E X) x Y - cov' (FiberBundle.extend E X) x Y
    simpa only [FiberBundle.extend_apply_self] using
      sub_eq_sub_iff_sub_eq_sub.mpr (hcov.trans hcov'.symm)
  have hskew : ∀ X Y Z : TangentSpace I x,
      inner ℝ (B X Y) Z = - inner ℝ (B X Z) Y := by
    intro X Y Z
    have hcov := (tangentMetricCompatible_iff cov).mp hmetric
      (x := x) (X := FiberBundle.extend E X) (σ := FiberBundle.extend E Y)
      (τ := FiberBundle.extend E Z) (FiberBundle.mdifferentiableAt_extend I E X)
      (FiberBundle.mdifferentiableAt_extend I E Y) (FiberBundle.mdifferentiableAt_extend I E Z)
    have hcov' := (tangentMetricCompatible_iff cov').mp hmetric'
      (x := x) (X := FiberBundle.extend E X) (σ := FiberBundle.extend E Y)
      (τ := FiberBundle.extend E Z) (FiberBundle.mdifferentiableAt_extend I E X)
      (FiberBundle.mdifferentiableAt_extend I E Y) (FiberBundle.mdifferentiableAt_extend I E Z)
    dsimp [B]
    rw [hdifference, hdifference]
    change inner ℝ
        (cov (FiberBundle.extend E Y) x X - cov' (FiberBundle.extend E Y) x X) Z =
      - inner ℝ
        (cov (FiberBundle.extend E Z) x X - cov' (FiberBundle.extend E Z) x X) Y
    rw [inner_sub_left, inner_sub_left]
    simp only [FiberBundle.extend_apply_self] at hcov hcov'
    have hcovY :
        d% (fun y ↦ inner ℝ (FiberBundle.extend E Y y) (FiberBundle.extend E Z y)) x X =
          inner ℝ (cov (FiberBundle.extend E Y) x X) Z +
            inner ℝ (cov (FiberBundle.extend E Z) x X) Y := by
      rw [hcov, real_inner_comm Y]
    have hcovY' :
        d% (fun y ↦ inner ℝ (FiberBundle.extend E Y y) (FiberBundle.extend E Z y)) x X =
          inner ℝ (cov' (FiberBundle.extend E Y) x X) Z +
            inner ℝ (cov' (FiberBundle.extend E Z) x X) Y := by
      rw [hcov', real_inner_comm Y]
    linarith
  have hzero : ∀ X Y : TangentSpace I x, B X Y = 0 :=
    SteklovLean.ConnectionUniqueness.bilinear_eq_zero_of_symm_metricSkew B hsymm hskew
  apply ContinuousLinearMap.ext
  intro X
  have hdiffσ := IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOn
    cov'.isCovariantDerivativeOn (x := x) (hx := Set.mem_univ x) (σ := σ) hσ
  have hBX : B X (σ x) = 0 := hzero X (σ x)
  dsimp [B] at hBX
  have hdiffσX := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A X) hdiffσ
  change (cov.difference cov' x (σ x)) X = (cov σ x - cov' σ x) X at hdiffσX
  rw [hdiffσX] at hBX
  exact sub_eq_zero.mp hBX

/-- The two correction closures compose: a supplied tangent connection remains `C^n` after the
metric and torsion corrections when the two displayed action-regularity obligations hold.  Both
obligations are retained explicitly; this does not prove them, identify a Levi--Civita connection,
or construct a Hessian. -/
theorem tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action
    (n : ℕ∞ω) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hmetric : TangentMetricCorrectionActionContMDiff n cov)
    (hcontorsion : ContorsionActionContMDiff n (tangentMetricCorrection cov)) :
    (tangentMetricTorsionFreeConnection cov).ContMDiffCovariantDerivative n := by
  apply tangentContorsionCorrection_contMDiffCovariantDerivative_of_action n
    (tangentMetricCorrection cov)
  · exact tangentMetricCorrection_contMDiffCovariantDerivative_of_action n cov hcov hmetric
  · exact hcontorsion

/- Under explicit C² bundle hypotheses, the two supplied-connection C¹ action consumers compose
to give C¹ regularity of the fully corrected supplied connection.  This remains separate from
the chart-assembled connection and from any Paper 1 Hessian claim. -/
theorem tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_one_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    [ContMDiffVectorBundle 2 E (fun x : M ↦ TangentSpace I x) I]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 1) :
    (tangentMetricTorsionFreeConnection cov).ContMDiffCovariantDerivative 1 := by
  have hmetric : TangentMetricCorrectionActionContMDiff 1 cov :=
    tangentMetricCorrectionActionContMDiff_one_of_smooth cov hcov
  have hcovMetric :
      (tangentMetricCorrection cov).ContMDiffCovariantDerivative 1 :=
    tangentMetricCorrection_contMDiffCovariantDerivative_of_action 1 cov hcov hmetric
  have hcontorsion : ContorsionActionContMDiff 1 (tangentMetricCorrection cov) :=
    contorsionActionContMDiff_one_of_smooth (tangentMetricCorrection cov) hcovMetric
  exact tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action
    1 cov hcov hmetric hcontorsion

end TorsionCorrection

end SteklovLean.TangentContorsion

section AxiomCheck

/-- info: 'SteklovLean.TangentContorsion.TangentMetricCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.TangentMetricCompatible

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrection

/-- info: 'SteklovLean.TangentContorsion.TangentMetricCorrectionActionContMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.TangentMetricCorrectionActionContMDiff

/-- info: 'SteklovLean.TangentContorsion.tangent_ofConnection_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangent_ofConnection_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrection_eq_self_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrection_eq_self_of_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_of_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_zero_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_zero_of_smooth

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_one_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrectionActionContMDiff_one_of_smooth

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_action

/-- info: 'SteklovLean.TangentContorsion.tangentMetricCompatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricCompatible_iff

/-- info: 'SteklovLean.TangentContorsion.torsion_addOneForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.torsion_addOneForm_apply

/-- info: 'SteklovLean.TangentContorsion.torsion_tangentMetricCorrection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.torsion_tangentMetricCorrection_apply

/-- info: 'SteklovLean.TangentContorsion.inner_torsion_tangentMetricCorrection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.inner_torsion_tangentMetricCorrection_apply

/-- info: 'SteklovLean.TangentContorsion.contMDiff_torsion_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiff_torsion_apply_zero

/-- info: 'SteklovLean.TangentContorsion.contMDiff_torsion_apply_one_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiff_torsion_apply_one_of_smooth

/-- info: 'SteklovLean.TangentContorsion.contMDiff_inner_torsion_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiff_inner_torsion_apply_one

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_apply_one_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_apply_one_of_eventuallyEq

/-- info: 'SteklovLean.TangentContorsion.contMDiff_inner_torsion_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiff_inner_torsion_apply_zero

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_apply_zero_of_eventuallyEq

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_frame_coordinate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_frame_coordinate_zero

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_frame_coordinate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_frame_coordinate_one

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_inner_torsion_tangentMetricCorrection_of_coordinates_eventually

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionAt

/-- info: 'SteklovLean.TangentContorsion.inner_tangentContorsionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.inner_tangentContorsionAt

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionAt_eq_zero_of_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionAt_eq_zero_of_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection_eq_self_of_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection_eq_self_of_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_metric

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFree_agree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFree_agree_at

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action

/-- info: 'SteklovLean.TangentContorsion.ContorsionActionContMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.ContorsionActionContMDiff

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_tangentContorsionAt_apply_of_contMDiff_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_tangentContorsionAt_apply_of_contMDiff_frame

/-- info: 'SteklovLean.TangentContorsion.contMDiffAt_tangentContorsionAt_of_contMDiff_frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contMDiffAt_tangentContorsionAt_of_contMDiff_frame_coordinates

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_of_local_frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_of_local_frame_coordinates

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_of_local_torsion_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_of_local_torsion_coordinates

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_zero_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_zero_of_smooth

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_one_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_one_of_smooth

/-- info: 'SteklovLean.TangentContorsion.eventually_mdifferentiableAt_tangent_frame_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.eventually_mdifferentiableAt_tangent_frame_of_mem

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_tangentMetricCorrection_of_local_base_torsion_metric_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_tangentMetricCorrection_of_local_base_torsion_metric_coordinates

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_tangentMetricCorrection_of_torsion_eq_zero_and_local_metric_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_tangentMetricCorrection_of_torsion_eq_zero_and_local_metric_coordinates

/-- info: 'SteklovLean.TangentContorsion.contorsionActionContMDiff_of_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.contorsionActionContMDiff_of_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection_contMDiffCovariantDerivative_of_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection_contMDiffCovariantDerivative_of_torsion_eq_zero

/-- info: 'SteklovLean.TangentContorsion.tangentContorsionCorrection_contMDiffCovariantDerivative_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentContorsionCorrection_contMDiffCovariantDerivative_of_action

/-- info: 'SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_one_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_one_of_smooth

end AxiomCheck
