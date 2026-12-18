module

public import SteklovLean.HuberH3CoordinateDeterminants
public import SteklovLean.RiemannianIsothermalManifoldLift
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

/-! H3: identify transitions of lifted isothermal charts with the exact
three-factor source-chart transition, retaining its orientation hypothesis. -/

noncomputable section
set_option autoImplicit false
open Bundle Manifold Module
open scoped ContDiff

namespace SteklovLean.RiemannianIsothermalLiftTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

open RiemannianIsothermalManifoldLift
open HuberH3CoordinateDeterminants

/-- For two actual isothermal model charts, the transition of their lifted
charts on the original manifold is exactly the three-factor map formed from
the second isothermal chart, the original manifold-chart transition, and the
inverse of the first isothermal chart. -/
theorem lifted_transition_eq_threeFactor
    {c d : M} (f g : OpenPartialHomeomorph E (ℝ × ℝ))
    (hcf : f.source ⊆ ClosableManifold.chartU I c)
    (hdg : g.source ⊆ ClosableManifold.chartU I d) :
    (lift I d g hdg) ∘ (lift I c f hcf).symm =
      (g ∘ (fun y : E => extChartAt I d ((extChartAt I c).symm y))) ∘ f.symm := by
  funext z
  simp [lift_apply, lift_symm_apply, Function.comp_apply]

/-- The actual lifted smooth-chart transition has positive Jacobian whenever
the two constructed isothermal maps are positive and the actual source-chart
transition is positive. The middle sign remains an explicit orientation
input; this adapter introduces no comparison atlas or target conformal
coordinates. -/
theorem lifted_transition_determinant_pos
    (bE : Basis (Fin 2) ℝ E) (bR : Basis (Fin 2) ℝ (ℝ × ℝ))
    {c d : M} (f g : OpenPartialHomeomorph E (ℝ × ℝ))
    (hcf : f.source ⊆ ClosableManifold.chartU I c)
    (hdg : g.source ⊆ ClosableManifold.chartU I d)
    (hf : ContDiffOn ℝ 1 f f.source)
    (hg : ContDiffOn ℝ 1 g g.source)
    (hfi : ContDiffOn ℝ 1 f.symm f.target)
    {z : ℝ × ℝ} (hz : z ∈ f.target)
    (hzin : extChartAt I d ((extChartAt I c).symm (f.symm z)) ∈ g.source)
    (hτ : DifferentiableAt ℝ
      (fun y : E => extChartAt I d ((extChartAt I c).symm y)) (f.symm z))
    (hτdet : 0 < coordinateDeterminant bE bE
      (fderiv ℝ (fun y : E => extChartAt I d ((extChartAt I c).symm y))
        (f.symm z)).toLinearMap)
    (hdf : 0 < coordinateDeterminant bE bR
      (fderiv ℝ g
        (extChartAt I d ((extChartAt I c).symm (f.symm z)))).toLinearMap)
    (hdgdet : 0 < coordinateDeterminant bE bR
      (fderiv ℝ f (f.symm z)).toLinearMap) :
    0 < coordinateDeterminant bR bR
      (fderiv ℝ ((lift I d g hdg) ∘ (lift I c f hcf).symm) z).toLinearMap := by
  let τ : E → E := fun y => extChartAt I d ((extChartAt I c).symm y)
  have hmodel := coordinateDeterminant_fderiv_threeFactorTransition_pos_of_pos
    bE bR g f τ hg hf hfi hz hzin hτ hτdet hdf hdgdet
  rw [lifted_transition_eq_threeFactor I f g hcf hdg]
  exact hmodel

end SteklovLean.RiemannianIsothermalLiftTransition

/-- info: 'SteklovLean.RiemannianIsothermalLiftTransition.lifted_transition_eq_threeFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalLiftTransition.lifted_transition_eq_threeFactor

/-- info: 'SteklovLean.RiemannianIsothermalLiftTransition.lifted_transition_determinant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianIsothermalLiftTransition.lifted_transition_determinant_pos
