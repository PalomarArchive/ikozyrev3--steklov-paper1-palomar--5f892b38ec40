module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ChartOverlap
public import SteklovLean.RiemannianVolume
public import SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# Weak first derivatives and the cotangent chart law

This file isolates the bundle algebra needed to turn coordinate first derivatives into an
intrinsic cotangent field.  It also records exactly why the current weak chart-transport
endpoint is not yet sufficient: `ChartOverlap.fullTransformedFirst` is the expected covector
pullback plus the scalar function times a Piola residual.  Vanishing of that residual is the
remaining analytic theorem; it is not hidden in an overlap-compatibility premise here.

No classical gradient, covariant Hessian, or global Sobolev promotion is asserted.
-/

open Bundle Manifold Set
open scoped Manifold

noncomputable section

namespace SteklovLean.WeakCotangentTransition

open SteklovLean.ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

/-- An honest intrinsic covector, written in the chart centred at `c`.
`tangentCoordChange I p c p` converts the canonical tangent coordinate at `p` to the
coordinate in the chart at `c`. -/
def chartCovector (c p : M) (ξ : E →L[ℝ] ℝ) : TangentSpace I p →L[ℝ] ℝ :=
  ξ.comp ((tangentCoordChange I p c p).comp
    (tangentModelEquiv (I := I) p).toContinuousLinearMap)

/-- Reading `chartCovector` on the frame of the same chart recovers its coordinate covector. -/
theorem chartCovector_chartFrameFib {c p : M} (hp : p ∈ (extChartAt I c).source)
    (ξ : E →L[ℝ] ℝ) (v : E) :
    chartCovector I c p ξ (SteklovLean.chartFrameFib I c p v) = ξ v := by
  unfold chartCovector
  simp only [ContinuousLinearMap.comp_apply]
  have hmodel : (tangentModelEquiv (I := I) p)
      (SteklovLean.chartFrameFib I c p v) = (tangentCoordChange I c p p) v := rfl
  change (tangentModelEquiv (I := I) p).toContinuousLinearMap
      (SteklovLean.chartFrameFib I c p v) = (tangentCoordChange I c p p) v at hmodel
  rw [hmodel]
  rw [tangentCoordChange_comp (I := I)
    (h := ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩)]
  rw [tangentCoordChange_self (I := I) hp]

/-- The clean inverse-Jacobian law for coordinate covectors is exactly the cocycle law of the
cotangent bundle.  Thus, once this clean law is proved a.e. for weak representatives, both
charts define the same intrinsic covector. -/
theorem chartCovector_eq_of_coordChange {c c' p : M}
    (hp : p ∈ (extChartAt I c).source) (hp' : p ∈ (extChartAt I c').source)
    {ξ ξ' : E →L[ℝ] ℝ}
    (hξ : ξ' = ξ.comp (tangentCoordChange I c' c p)) :
    chartCovector I c' p ξ' = chartCovector I c p ξ := by
  ext X
  unfold chartCovector
  simp only [ContinuousLinearMap.comp_apply]
  rw [hξ]
  simp only [ContinuousLinearMap.comp_apply]
  let xE : E := tangentModelEquiv (I := I) p X
  change ξ ((tangentCoordChange I c' c p) ((tangentCoordChange I p c' p) xE)) =
    ξ ((tangentCoordChange I p c p) xE)
  rw [tangentCoordChange_comp (I := I)
    (h := ⟨⟨mem_extChartAt_source p, hp'⟩, hp⟩)]

section Basis

variable {ι : Type*} [Fintype ι]

/-- The coordinate covector reconstructed from its readings on a finite basis. -/
def basisCovector (b : Module.Basis ι ℝ E) (g : ι → ℝ) : E →L[ℝ] ℝ :=
  ∑ i, g i • LinearMap.toContinuousLinearMap (b.coord i)

theorem basisCovector_apply (b : Module.Basis ι ℝ E) (g : ι → ℝ) (v : E) :
    basisCovector b g v = ∑ i, g i * b.coord i v := by
  simp [basisCovector]

/-- The principal (tensorial) part of the first-derivative transition formula. -/
def transformedFirstPrincipal (b : Module.Basis ι ℝ E) (x x' : M) (w : E)
    (g : ι → E → ℝ) (z : E) : ℝ :=
  ∑ i, b.coord i (fderivWithin ℝ
      (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
      ((extChartAt I x).symm.trans (extChartAt I x')).source z w) *
    g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z)

/-- The precise Piola residual left in the current weak transition formula.  It is the
coordinate divergence of the Jacobian-weighted inverse differential, divided by the absolute
Jacobian.  Its vanishing is a theorem about a `C²` transition map, not a definitional fact. -/
def piolaResidual (b : Module.Basis ι ℝ E) (x x' : M) (w : E) (z : E) : ℝ :=
  (∑ i, fderiv ℝ (fun y ↦ |(fderivWithin ℝ
      (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y) w))
      (((extChartAt I x').symm.trans (extChartAt I x)).symm z) (b i)) /
    |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|

/-- Exact decomposition of the already proved weak target representative.  The second summand
is displayed rather than silently treated as zero. -/
theorem fullTransformedFirst_eq_principal_add_piola
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) (f : E → ℝ)
    (g : ι → E → ℝ) (z : E) :
    SteklovLean.fullTransformedFirst (I := I) b x x' w f g z =
      transformedFirstPrincipal (I := I) b x x' w g z +
        piolaResidual (I := I) b x x' w z *
          f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
  rfl

/-- Once the Piola residual is proved to vanish, the existing weak transition representative
reduces to the clean cotangent principal term. -/
theorem fullTransformedFirst_eq_principal_of_piola
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) (f : E → ℝ)
    (g : ι → E → ℝ) (z : E)
    (hpiola : piolaResidual (I := I) b x x' w z = 0) :
    SteklovLean.fullTransformedFirst (I := I) b x x' w f g z =
      transformedFirstPrincipal (I := I) b x x' w g z := by
  rw [fullTransformedFirst_eq_principal_add_piola, hpiola, zero_mul, add_zero]

end Basis

end SteklovLean.WeakCotangentTransition

section AxiomCheck

/-- info: 'SteklovLean.WeakCotangentTransition.chartCovector_chartFrameFib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentTransition.chartCovector_chartFrameFib

/-- info: 'SteklovLean.WeakCotangentTransition.chartCovector_eq_of_coordChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentTransition.chartCovector_eq_of_coordChange

/-- info: 'SteklovLean.WeakCotangentTransition.fullTransformedFirst_eq_principal_add_piola' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentTransition.fullTransformedFirst_eq_principal_add_piola

/-- info: 'SteklovLean.WeakCotangentTransition.fullTransformedFirst_eq_principal_of_piola' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentTransition.fullTransformedFirst_eq_principal_of_piola

end AxiomCheck
