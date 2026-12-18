module

public import SteklovLean.BoundaryCauchyDifferential
public import SteklovLean.BoundaryContinuousZero
public import SteklovLean.FullChartInwardConormalCurve
public import SteklovLean.FullChartBoundaryCoordinateFields
public import SteklovLean.CoordinateCombinationReading

@[expose] public section

/-! Boundary Cauchy data of original ambient linear functions. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.AmbientLinearBoundaryCauchy
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartGlobalBoundaryMeasure
open FullChartCenteredBoundaryGeometry FullChartInwardConormalCurve
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The true scalar differential of an ambient linear function is its linear
reading of the original immersion differential. -/
theorem differential_linear (L : Ambient3 →L[ℝ] ℝ) (p : M) :
    mvfderiv I (fun p ↦ L (F.toFun p)) p = L.comp (ambientDifferential F p) := by
  have hL : MDifferentiableAt 𝓘(ℝ, Ambient3) 𝓘(ℝ, ℝ) (L : Ambient3 → ℝ) (F.toFun p) :=
    L.differentiableAt.mdifferentiableAt
  have hF : MDifferentiableAt I 𝓘(ℝ, Ambient3) F.toFun p :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  change mfderiv I 𝓘(ℝ, ℝ) (L ∘ F.toFun) p = L.comp (mfderiv I 𝓘(ℝ, Ambient3) F.toFun p)
  rw [mfderiv_comp p hL hF, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- A zero original physical boundary reading of an ambient linear function,
with the source free-boundary geometry, gives pointwise zero value and full
zero differential at every genuine boundary point. -/
theorem cauchy_of_ae_zero
    (C : CountableChartCover (M := M) I) (hboundary : IsCompact ((I).boundary M))
    (hunit : ∀ p ∈ (I).boundary M, ‖F.toFun p‖ = 1)
    (horth : ∀ p ∈ (I).boundary M, ∀ w : Ambient3, inner ℝ (F.toFun p) w = 0 →
      inner ℝ (ambientDifferential F p (conormal F b p p)) w = 0)
    (hext : ∀ p ∈ (I).boundary M,
      IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2) (range I) 0)
    (L : Ambient3 →L[ℝ] ℝ)
    (hz : (fun p ↦ L (F.toFun p)) =ᵐ[boundaryMeasure e C F hboundary] 0) :
    ∀ p ∈ (I).boundary M, L (F.toFun p) = 0 ∧ mvfderiv I (fun p ↦ L (F.toFun p)) p = 0 := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun p ↦ L (F.toFun p)) :=
    (L.contDiff.contMDiff).comp (F.contMDiff_two.of_le (by norm_num))
  have hb := BoundaryContinuousZero.eq_zero_on_boundary e C F hboundary hf.continuous hz
  have hn : ∀ p ∈ (I).boundary M,
      mvfderiv I (fun p ↦ L (F.toFun p)) p (conormal F b p p) = 0 := by
    intro p hp
    have h := (conormal_eq_neg_position_of_exterior e F p hp (hunit p hp) (horth p hp) (hext p hp)).1
    rw [differential_linear, ContinuousLinearMap.comp_apply, h, map_neg, hb p hp, neg_zero]
  intro p hp
  exact ⟨hb p hp, BoundaryCauchyDifferential.differential_eq_zero e F hf hb hn p hp⟩

/-- A linear relation among the actual coordinate boundary L² classes gives
zero Cauchy data for the literal coordinate combination on the original surface.
This does not assert boundary unique continuation or independence. -/
theorem coordinate_cauchy_of_linear_relation
    (C : CountableChartCover (M := M) I) (hboundary : IsCompact ((I).boundary M))
    (hunit : ∀ p ∈ (I).boundary M, ‖F.toFun p‖ = 1)
    (horth : ∀ p ∈ (I).boundary M, ∀ w : Ambient3, inner ℝ (F.toFun p) w = 0 →
      inner ℝ (ambientDifferential F p (conormal F b p p)) w = 0)
    (hext : ∀ p ∈ (I).boundary M,
      IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2) (range I) 0)
    (c : Fin 3 → ℝ)
    (hrel : ∑ i, c i • FullChartBoundaryCoordinateFields.coordinateField e C F hboundary i = 0) :
    ∀ p ∈ (I).boundary M, (∑ i, c i * F.immersionCoordinate i p) = 0 ∧
      mvfderiv I (fun p ↦ ∑ i, c i * F.immersionCoordinate i p) p = 0 := by
  let L : Ambient3 →L[ℝ] ℝ := ∑ i, c i • ambientCoordinate i
  have hfun : (fun p ↦ L (F.toFun p)) = (fun p ↦ ∑ i, c i * F.immersionCoordinate i p) := by
    funext p
    simp [L, C2Immersion.immersionCoordinate]
  have hr := CoordinateCombinationReading.value_sum_ae (boundaryMeasure e C F hboundary)
    (LinearMap.id : BoundaryL2 e C F hboundary →ₗ[ℝ] BoundaryL2 e C F hboundary)
    (FullChartBoundaryCoordinateFields.coordinateField e C F hboundary)
    F.immersionCoordinate
    (FullChartBoundaryCoordinateFields.coordinateField_coe_ae e C F hboundary) c
  simp only [LinearMap.id_apply, hrel] at hr
  have hz : (fun p ↦ L (F.toFun p)) =ᵐ[boundaryMeasure e C F hboundary] 0 := by
    rw [hfun]
    exact hr.symm.trans (Lp.coeFn_zero ℝ 2 (boundaryMeasure e C F hboundary))
  have h := cauchy_of_ae_zero e F C hboundary hunit horth hext L hz
  change ∀ p ∈ (I).boundary M, (fun p ↦ L (F.toFun p)) p = 0 ∧
    mvfderiv I (fun p ↦ L (F.toFun p)) p = 0 at h
  rw [hfun] at h
  exact h

end SteklovLean.AmbientLinearBoundaryCauchy

/-- info: 'SteklovLean.AmbientLinearBoundaryCauchy.differential_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AmbientLinearBoundaryCauchy.differential_linear

/-- info: 'SteklovLean.AmbientLinearBoundaryCauchy.cauchy_of_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AmbientLinearBoundaryCauchy.cauchy_of_ae_zero

/-- info: 'SteklovLean.AmbientLinearBoundaryCauchy.coordinate_cauchy_of_linear_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AmbientLinearBoundaryCauchy.coordinate_cauchy_of_linear_relation
