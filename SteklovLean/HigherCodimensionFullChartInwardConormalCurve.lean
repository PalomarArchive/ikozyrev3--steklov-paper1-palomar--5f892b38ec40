module

public import SteklovLean.HigherCodimensionFullChartCenteredBoundaryGeometry
public import SteklovLean.HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
namespace SteklovLean.HigherCodimensionFullChartInwardConormalCurve

variable {n : ℕ}
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
open FullChartAffineWeakJet HigherCodimensionFullChartMetricConormal HigherCodimensionFullChartCenteredBoundaryGeometry
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]
  (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) (p : M)

/-- At the center, the actual metric conormal has strictly negative model normal coordinate. -/
theorem conormal_normal_neg :
    coordinateFrame e (conormal F (halfSpaceBasis e) p p) 0 < 0 := by
  have ha (i : Fin 2) : axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e))
      (halfSpaceBasis e) p i p = halfSpaceBasis e i := by
    rw [axis_eq_chartFrame e p p (mem_chart_source (EuclideanHalfSpace 2) p) i]
    change chartFrame ((𝓡∂ 2).transContinuousLinearEquiv e) p p (halfSpaceBasis e i) = _
    rw [chartFrame_center]
    rfl
  rw [conormal_eq_coefficients]
  simp only [ha]
  change coordinateFrame e
    (conormalCoeff F (halfSpaceBasis e) p 0 p • (halfSpaceBasis e 0 : E) +
      conormalCoeff F (halfSpaceBasis e) p 1 p • (halfSpaceBasis e 1 : E)) 0 < 0
  rw [map_add, map_smul, map_smul, coordinateFrame_basis, coordinateFrame_basis]
  change conormalCoeff F (halfSpaceBasis e) p 0 p * 1 +
    conormalCoeff F (halfSpaceBasis e) p 1 p * 0 < 0
  simpa [conormalCoeff] using
    (neg_neg_of_pos (normalScale_pos F (halfSpaceBasis e) p p
      (mem_chart_source (EuclideanHalfSpace 2) p)))

/-- Opposite to the metric conormal is a genuine inward model velocity. -/
theorem neg_conormal_mem_model :
    -conormal F (halfSpaceBasis e) p p ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) := by
  have hmem (v : E) : v ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) ↔
      0 ≤ coordinateFrame e v 0 := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range, e.image_eq_preimage_symm,
      mem_preimage, range_modelWithCornersEuclideanHalfSpace]
    rfl
  apply (hmem (-conormal F (halfSpaceBasis e) p p)).mpr
  have hneg (v : E) : coordinateFrame e (-v) 0 = -(coordinateFrame e v 0) := by
    rw [map_neg, Pi.neg_apply]
  exact (hneg (conormal F (halfSpaceBasis e) p p)).symm ▸
    le_of_lt (neg_pos.mpr (conormal_normal_neg e F p))

/-- The actual inverse-chart ray points inward with immersed velocity opposite to the conormal. -/
theorem immersed_inward_ray_hasDerivWithinAt
    (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ F.toFun (centeredExtChartInv e p (t • -conormal F (halfSpaceBasis e) p p)))
      (-ambientDifferential F p (conormal F (halfSpaceBasis e) p p)) (Ici 0) 0 := by
  simpa only [map_neg] using! immersion_ray_hasDerivWithinAt e F p hp
    (-conormal F (halfSpaceBasis e) p p) (neg_conormal_mem_model e F p)

/-- The original sphere orthogonality and exterior chart geometry determine
both the conormal sign and all coordinate boundary equations. The inward
curve and its differential are constructed, not assumptions. -/
theorem conormal_eq_neg_position_of_exterior
    (hp : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p)
    (hunit : ‖F.toFun p‖ = 1)
    (horth : ∀ w : (AmbientN n), (inner ℝ (F.toFun p) w : ℝ) = 0 →
      (inner ℝ (ambientDifferential F p (conormal F (halfSpaceBasis e) p p)) w : ℝ) = 0)
    (hext : IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2)
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)) 0) :
    ambientDifferential F p (conormal F (halfSpaceBasis e) p p) = -F.toFun p ∧
      ∀ i : Fin n, coordinateDifferential F i p (conormal F (halfSpaceBasis e) p p) =
        -F.immersionCoordinate i p := by
  let G : HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry.IntrinsicExteriorFreeBoundaryPointData F p :=
    { outwardConormal := conormal F (halfSpaceBasis e) p p
      position_unit := hunit
      conormal_induced_unit := conormal_unit F (halfSpaceBasis e) p p
        (mem_chart_source (EuclideanHalfSpace 2) p)
      freeBoundary_orthogonal := horth
      inwardCurve := fun t : ℝ ↦ centeredExtChartInv e p (t • -conormal F (halfSpaceBasis e) p p)
      inwardCurve_zero := by simpa only [zero_smul] using! centeredExtChartInv_zero e p
      inwardCurve_ambient_hasDerivWithinAt := immersed_inward_ray_hasDerivWithinAt e F p hp
      exterior_domain := immersion_ray_exterior_domain e F p
        (-conormal F (halfSpaceBasis e) p p) (neg_conormal_mem_model e F p) hext }
  exact ⟨G.ambientDifferential_outwardConormal_eq_neg_position,
    G.coordinateDifferential_eq_neg_coordinate⟩

end SteklovLean.HigherCodimensionFullChartInwardConormalCurve

/-- info: 'SteklovLean.HigherCodimensionFullChartInwardConormalCurve.conormal_normal_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartInwardConormalCurve.conormal_normal_neg

/-- info: 'SteklovLean.HigherCodimensionFullChartInwardConormalCurve.neg_conormal_mem_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartInwardConormalCurve.neg_conormal_mem_model

/-- info: 'SteklovLean.HigherCodimensionFullChartInwardConormalCurve.immersed_inward_ray_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartInwardConormalCurve.immersed_inward_ray_hasDerivWithinAt

/-- info: 'SteklovLean.HigherCodimensionFullChartInwardConormalCurve.conormal_eq_neg_position_of_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartInwardConormalCurve.conormal_eq_neg_position_of_exterior
