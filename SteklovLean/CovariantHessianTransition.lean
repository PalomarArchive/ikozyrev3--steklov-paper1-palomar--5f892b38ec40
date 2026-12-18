module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ChartLocalH2

@[expose] public section

/-!
# Covariant Hessian transition law in fixed chart coordinates

Raw second partial derivatives are not tensorial.  This file isolates the exact correction that
makes them tensorial.  If `Gamma` is the coordinate connection coefficient, the corrected scalar
Hessian is

`D2 u - D1 u (Gamma)`.

The coordinate-change theorem uses the genuine inhomogeneous Christoffel law.  Its second-
derivative term cancels the corresponding term in the ordinary second chain rule.  The final
consumer applies this algebra to the project's actual extended-chart transition and canonical
classical chart derivatives.

This is a smooth pointwise transition theorem.  It neither declares raw second partials
tensorial nor promotes arbitrary weak chart witnesses to a global invariant Hessian.
-/

open Set
open scoped Manifold

noncomputable section

namespace SteklovLean.CovariantHessianTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate expression `D²u - Du ∘ Gamma` of a scalar covariant Hessian. -/
def correctedChartHessian
    (d1 : E →L[ℝ] ℝ) (d2 : E →L[ℝ] E →L[ℝ] ℝ)
    (Gamma : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  d2 - (ContinuousLinearMap.postcomp E d1).comp Gamma

@[simp]
theorem correctedChartHessian_apply
    (d1 : E →L[ℝ] ℝ) (d2 : E →L[ℝ] E →L[ℝ] ℝ)
    (Gamma : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    correctedChartHessian d1 d2 Gamma v w = d2 v w - d1 (Gamma v w) := by
  rfl

/-- Pull both covariant slots of a scalar bilinear form back through a linear coordinate
change. -/
def pullbackBilinear (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  B.bilinearComp A A

@[simp]
theorem pullbackBilinear_apply
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    pullbackBilinear A B v w = B (A v) (A w) := by
  rfl

/-- Pointwise inhomogeneous transformation law for connection coefficients.  `A` is the first
derivative of the coordinate change and `B` its second derivative. -/
def ChristoffelTransformAt
    (A : E →L[ℝ] E) (B : E → E → E)
    (Gamma Gamma' : E →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ v w, A (Gamma' v w) = B v w + Gamma (A v) (A w)

/-- The algebraic cancellation behind tensoriality of the covariant Hessian.  In particular,
the theorem does not assert the false transformation law for `d2'` alone: its inhomogeneous `B`
term is present explicitly and cancels only against the same term in the Christoffel law. -/
theorem correctedChartHessian_transform
    {d1 d1' : E →L[ℝ] ℝ} {d2 d2' : E →L[ℝ] E →L[ℝ] ℝ}
    {Gamma Gamma' : E →L[ℝ] E →L[ℝ] E}
    {A : E →L[ℝ] E} {B : E → E → E}
    (h1 : ∀ v, d1' v = d1 (A v))
    (h2 : ∀ v w, d2' v w = d1 (B v w) + d2 (A v) (A w))
    (hGamma : ChristoffelTransformAt A B Gamma Gamma') :
    correctedChartHessian d1' d2' Gamma' =
      pullbackBilinear A (correctedChartHessian d1 d2 Gamma) := by
  ext v w
  simp only [correctedChartHessian_apply, pullbackBilinear_apply]
  rw [h1, h2, hGamma v w, map_add]
  ring

/-- The first derivative of the actual extended-coordinate transition at an overlap point. -/
def extCoordChangeFirst
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] (x x' : M) (y : E) : E →L[ℝ] E :=
  fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y

/-- The ordered second derivative of the actual extended-coordinate transition, in the exact
orientation appearing in the scalar second chain rule. -/
def extCoordChangeSecond
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] (x x' : M) (y v w : E) : E :=
  fderiv ℝ
    (fun z ↦ fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The actual first derivatives of two smooth chart readings obey the homogeneous first-order
transition rule at an interior overlap point. -/
theorem fderiv_chartRep_ext_coord_change_of_mem_interior_source
    (x x' : M) {u : M → ℝ}
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) (v : E) :
    fderiv ℝ (ClosableManifold.chartRep I x' u) y v =
      fderiv ℝ (ClosableManifold.chartRep I x u)
        (((extChartAt I x').symm.trans (extChartAt I x)) y)
        (extCoordChangeFirst (I := I) x x' y v) := by
  let T : E → E := ↑(extChartAt I x) ∘ ↑(extChartAt I x').symm
  have hEq : ClosableManifold.chartRep I x' u =ᶠ[nhds y]
      (ClosableManifold.chartRep I x u) ∘ T := by
    filter_upwards [isOpen_interior.mem_nhds hy, isOpen_interior.mem_nhds hyint] with z hz hzint
    exact ChartLocalH2.chartRep_ext_coord_change_eq I x x' u (interior_subset hz) hzint
  have hT : ContDiffAt ℝ 2 T y := by
    exact (contDiffOn_ext_coord_change (I := I) (n := 2) x x').contDiffAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)
  have hComp : fderiv ℝ ((ClosableManifold.chartRep I x u) ∘ T) y =
      (fderiv ℝ (ClosableManifold.chartRep I x u) (T y)).comp (fderiv ℝ T y) := by
    exact fderiv_comp (x := y)
      ((hchart.differentiable (by norm_num)) (T y))
      (hT.differentiableAt (by norm_num))
  have hDeriv := hEq.fderiv_eq (𝕜 := ℝ)
  have hApply := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hDeriv
  rw [hComp] at hApply
  have hPoint : fderiv ℝ (ClosableManifold.chartRep I x' u) y v =
      fderiv ℝ (ClosableManifold.chartRep I x u) (T y) (fderiv ℝ T y v) := by
    simpa only [ContinuousLinearMap.comp_apply] using hApply
  simpa [T, extCoordChangeFirst] using hPoint

/-- Exact smooth covariant-Hessian transition law for the project's actual extended charts.
The only connection input is the genuine Christoffel transformation law.  Ordinary first and
second derivative transition identities are derived here from the smooth chart readings; neither
raw-second tensoriality nor a weak-to-classical identification is assumed. -/
theorem correctedChartHessian_ext_coord_change_of_mem_interior_source
    (x x' : M) {u : M → ℝ}
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u))
    (hchart' : ContDiff ℝ 2 (ClosableManifold.chartRep I x' u)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I))
    (Gamma Gamma' : E →L[ℝ] E →L[ℝ] E)
    (hGamma : ChristoffelTransformAt (extCoordChangeFirst (I := I) x x' y)
      (extCoordChangeSecond (I := I) x x' y) Gamma Gamma') :
    correctedChartHessian
        (fderiv ℝ (ClosableManifold.chartRep I x' u) y)
        (ChartLocalH2.chartSecondDerivative I x' u y) Gamma' =
      pullbackBilinear (extCoordChangeFirst (I := I) x x' y)
        (correctedChartHessian
          (fderiv ℝ (ClosableManifold.chartRep I x u)
            (((extChartAt I x').symm.trans (extChartAt I x)) y))
          (ChartLocalH2.chartSecondDerivative I x u
            (((extChartAt I x').symm.trans (extChartAt I x)) y)) Gamma) := by
  refine correctedChartHessian_transform
    (B := extCoordChangeSecond (I := I) x x' y) ?_ ?_ hGamma
  · exact fderiv_chartRep_ext_coord_change_of_mem_interior_source
      (I := I) x x' hchart hy hyint
  · intro v w
    have hsecond :=
      ChartLocalH2.chartSecondDerivative_ext_coord_change_of_mem_interior_source
        (I := I) x x' hchart hchart' hy hyint v w
    let yx := ((extChartAt I x').symm.trans (extChartAt I x)) y
    let A := extCoordChangeFirst (I := I) x x' y
    have hsymm :
        fderiv ℝ (fderiv ℝ (ClosableManifold.chartRep I x u)) yx (A v) (A w) =
          fderiv ℝ (fderiv ℝ (ClosableManifold.chartRep I x u)) yx (A w) (A v) := by
      exact (contDiff_iff_contDiffAt.mp hchart yx).isSymmSndFDerivAt
        (by norm_num) (A v) (A w)
    calc
      ChartLocalH2.chartSecondDerivative I x' u y v w =
          fderiv ℝ (ClosableManifold.chartRep I x u) yx
              (extCoordChangeSecond (I := I) x x' y v w) +
            fderiv ℝ (fderiv ℝ (ClosableManifold.chartRep I x u)) yx
              (A v) (A w) := by
        simpa [yx, A, extCoordChangeFirst, extCoordChangeSecond] using hsecond
      _ = fderiv ℝ (ClosableManifold.chartRep I x u) yx
              (extCoordChangeSecond (I := I) x x' y v w) +
            ChartLocalH2.chartSecondDerivative I x u yx (A v) (A w) := by
        rw [hsymm]
        rfl

end SteklovLean.CovariantHessianTransition

section AxiomCheck

/-- info: 'SteklovLean.CovariantHessianTransition.correctedChartHessian_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianTransition.correctedChartHessian_transform

/-- info: 'SteklovLean.CovariantHessianTransition.correctedChartHessian_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessianTransition.correctedChartHessian_ext_coord_change_of_mem_interior_source

end AxiomCheck
