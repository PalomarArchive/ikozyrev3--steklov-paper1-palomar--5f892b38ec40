module

public import SteklovLean.FullChartBoundaryL2Change

@[expose] public section

/-!
# Literal immersion coordinates in the canonical physical boundary L² space

The measure is finite and supported on the compact physical boundary. Thus
continuous coordinates belong to L² without an interior Sobolev or trace premise.
Their bounded pairing is the actual boundary integral and respects atlas change.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartBoundaryCoordinateFields

open FullChartGlobalBoundaryMeasure ImmersionCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- Continuous physical fields are square integrable against the actual compact
boundary measure; compactness of the whole manifold is unnecessary. -/
theorem continuous_memLp {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 (boundaryMeasure e C F hboundary) := by
  letI := (boundaryMeasure_spec e C F hboundary).1
  have hB : ∀ᵐ p ∂(boundaryMeasure e C F hboundary),
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C F hboundary).2.1]
    exact ae_restrict_mem hboundary.measurableSet
  obtain ⟨K, hK⟩ := (hboundary.image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable K
    (hB.mono (fun p hp ↦ hK _ (mem_image_of_mem f hp)))

/-- The original ambient coordinate, as an actual physical boundary L² class. -/
def coordinateField (i : Fin 3) : BoundaryL2 e C F hboundary :=
  (continuous_memLp e C F hboundary (F.immersionCoordinate_contMDiff_two i).continuous).toLp
    (F.immersionCoordinate i)

/-- Every coordinate class reads the literal restriction of the same immersion. -/
theorem coordinateField_coe_ae (i : Fin 3) :
    (coordinateField e C F hboundary i : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary]
      F.immersionCoordinate i := MemLp.coeFn_toLp _

/-- Coordinate fields are preserved by canonical physical atlas change. -/
theorem coordinateField_change
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (i : Fin 3) :
    boundaryL2Change e C D F hboundary (coordinateField e C F hboundary i) =
      coordinateField e D F hboundary i := by
  apply Lp.ext
  rw [boundaryL2Change_coe]
  have h := coordinateField_coe_ae e C F hboundary i
  have h' := h.filter_mono (le_of_eq (congrArg (fun ν : Measure M ↦ ae ν)
    (boundaryMeasure_independent_cover e C F D hboundary).symm))
  exact h'.trans (coordinateField_coe_ae e D F hboundary i).symm

/-- Integration against the literal coordinate is a bounded real linear functional. -/
def coordinatePairing (i : Fin 3) : BoundaryL2 e C F hboundary →L[ℝ] ℝ :=
  innerSL ℝ (coordinateField e C F hboundary i)

/-- The actual coordinate times every L² field is genuinely integrable. -/
theorem integrable_coordinate_product (i : Fin 3) (f : BoundaryL2 e C F hboundary) :
    Integrable (fun p ↦ F.immersionCoordinate i p * (f : M → ℝ) p)
      (boundaryMeasure e C F hboundary) := by
  have h : Integrable (fun p ↦ (coordinateField e C F hboundary i : M → ℝ) p * (f : M → ℝ) p)
      (boundaryMeasure e C F hboundary) := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (coordinateField e C F hboundary i) f
  exact h.congr ((coordinateField_coe_ae e C F hboundary i).mul .rfl)

/-- This functional is the integral with the literal immersion coordinate. -/
theorem coordinatePairing_eq_integral (i : Fin 3) (f : BoundaryL2 e C F hboundary) :
    coordinatePairing e C F hboundary i f =
      ∫ p, F.immersionCoordinate i p * (f : M → ℝ) p ∂(boundaryMeasure e C F hboundary) := by
  change inner ℝ (coordinateField e C F hboundary i) f = _
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae ((coordinateField_coe_ae e C F hboundary i).mul .rfl)

/-- The norm bound uses the L² norm of the actual coordinate. -/
theorem norm_coordinatePairing_le (i : Fin 3) (f : BoundaryL2 e C F hboundary) :
    ‖coordinatePairing e C F hboundary i f‖ ≤ ‖coordinateField e C F hboundary i‖ * ‖f‖ := by
  change ‖inner ℝ (coordinateField e C F hboundary i) f‖ ≤ _
  exact norm_inner_le_norm _ _

/-- Changing the original countable atlas leaves coordinate integration unchanged. -/
theorem coordinatePairing_change
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (i : Fin 3) (f : BoundaryL2 e C F hboundary) :
    coordinatePairing e D F hboundary i (boundaryL2Change e C D F hboundary f) =
      coordinatePairing e C F hboundary i f := by
  rw [coordinatePairing_eq_integral, coordinatePairing_eq_integral, boundaryL2Change_coe]
  exact congrArg (fun ν : Measure M ↦ ∫ p, F.immersionCoordinate i p * (f : M → ℝ) p ∂ν)
    (boundaryMeasure_independent_cover e C F D hboundary).symm

end SteklovLean.FullChartBoundaryCoordinateFields

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.continuous_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.continuous_memLp

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinateField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinateField

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinateField_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinateField_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinateField_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinateField_change

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.integrable_coordinate_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.integrable_coordinate_product

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing_eq_integral

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.norm_coordinatePairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.norm_coordinatePairing_le

/-- info: 'SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCoordinateFields.coordinatePairing_change
