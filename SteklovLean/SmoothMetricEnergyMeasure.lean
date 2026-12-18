module

public import SteklovLean.SmoothRiemannianBoundaryDensity
public import SteklovLean.FullChartAffineWeakJet

@[expose] public section

/-! # The physical area measure is unchanged by lowering metric regularity

The residual construction uses a smooth Riemannian metric, while the compact
energy solver only asks for order-one regularity.  Lowering the regularity
field does not change the metric tensor, the induced Riemannian bundle, or
the physical area measure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold

namespace SteklovLean.SmoothMetricEnergyMeasure

open FullChartAffineWeakJet

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The order-one view of a smooth metric, with the tensor unchanged. -/
def metricOne
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I 1
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x) :=
  { g with contMDiff := g.contMDiff.of_le (by simp) }

@[simp] theorem metricOne_inner
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) (x : X) :
    (metricOne e g).inner x = g.inner x := rfl

theorem metricOne_toRiemannianMetric
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) :
    (metricOne e g).toRiemannianMetric = g.toRiemannianMetric := rfl

/-- Physical area measure formed directly from the smooth metric. -/
def smoothAreaMeasure
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) : Measure X :=
  letI : RiemannianBundle (fun x : X ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  Pointwise.riemannianMeasure (M := X) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)

/-- Physical area measure formed after lowering the same metric to order one. -/
def energyAreaMeasure
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) : Measure X :=
  let g1 := metricOne e g
  letI : RiemannianBundle (fun x : X ↦ TangentSpace I x) :=
    ⟨g1.toRiemannianMetric⟩
  Pointwise.riemannianMeasure (M := X) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)

/-- Lowering regularity does not even propositionally alter the area measure:
both definitions reduce to the same metric tensor. -/
theorem smoothAreaMeasure_eq_energyAreaMeasure
    (g : ContMDiffRiemannianMetric I ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)) :
    smoothAreaMeasure e g = energyAreaMeasure e g := rfl

end SteklovLean.SmoothMetricEnergyMeasure

/-- info: 'SteklovLean.SmoothMetricEnergyMeasure.smoothAreaMeasure_eq_energyAreaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMetricEnergyMeasure.smoothAreaMeasure_eq_energyAreaMeasure
