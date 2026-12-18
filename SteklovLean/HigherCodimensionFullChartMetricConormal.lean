module

public import SteklovLean.HigherCodimensionImmersionChartConormal
public import SteklovLean.FullChartAffineWeakJet

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Metric conormal coefficients in the actual half-space trace coordinates

The basis and linear coordinates here are exactly those of the common
geometric weak jet. In particular, the first component of the unit metric
conormal is negative, and orthogonality refers to the actual immersed
boundary tangent line. No orthogonality of the coordinate axes is imposed.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.HigherCodimensionFullChartMetricConormal

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
open FullChartAffineWeakJet HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

/-- The affine trace frame reads the actual coordinates of its half-space basis. -/
theorem coordinateFrame_apply_eq_repr (v : E) (i : Fin 2) :
    coordinateFrame e v i = (halfSpaceBasis e).repr v i := by
  calc
    coordinateFrame e v i =
        coordinateFrame e (∑ j, (halfSpaceBasis e).repr v j • halfSpaceBasis e j) i := by
      rw [(halfSpaceBasis e).sum_repr]
    _ = (halfSpaceBasis e).repr v i := by
      simp only [map_sum, map_smul, coordinateFrame_basis,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinateAxis_apply]
      simp [eq_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]
  (F : C2Immersion n (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The axes in the conormal construction are the physical chart frame used
to read the compatible weak derivatives. -/
theorem axis_eq_chartFrame (c p : M) (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (i : Fin 2) :
    axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (halfSpaceBasis e) c i p =
      chartFrameFib ((𝓡∂ 2).transContinuousLinearEquiv e) c p (halfSpaceBasis e i) := by
  exact (DFunLike.congr_fun
    (chartFrame_eq_symmL ((𝓡∂ 2).transContinuousLinearEquiv e) hp) (halfSpaceBasis e i)).symm

/-- The constructed coefficients are literally the components of the metric
conormal in the coordinates used by the flat trace and Fourier operators. -/
theorem coordinateConormal_apply (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (i : Fin 2) :
    coordinateFrame e
      ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e))
        c).continuousLinearMapAt ℝ p (conormal F (halfSpaceBasis e) c p)) i =
      conormalCoeff F (halfSpaceBasis e) c i p := by
  rw [coordinateFrame_apply_eq_repr]
  exact conormal_coordinates F (halfSpaceBasis e) c p hp i

/-- The metric unit conormal points toward decreasing normal half-space
coordinate, including at every physical boundary point of this chart. -/
theorem coordinateConormal_normal_neg (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    coordinateFrame e
      ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e))
        c).continuousLinearMapAt ℝ p (conormal F (halfSpaceBasis e) c p)) 0 < 0 := by
  rw [coordinateFrame_apply_eq_repr]
  exact conormal_outward F (halfSpaceBasis e) c p hp

/-- Every model vector with zero first trace coordinate is orthogonal to
the constructed conormal after transport by the actual physical chart frame. -/
theorem conormal_orthogonal_boundary_direction (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (v : E) (hv : coordinateFrame e v 0 = 0) :
    firstFundamentalForm F p (conormal F (halfSpaceBasis e) c p)
      (chartFrameFib ((𝓡∂ 2).transContinuousLinearEquiv e) c p v) = 0 := by
  have hv' : (halfSpaceBasis e).repr v 0 = 0 := by
    rwa [coordinateFrame_apply_eq_repr] at hv
  have hframe := DFunLike.congr_fun
    (chartFrame_eq_symmL ((𝓡∂ 2).transContinuousLinearEquiv e) hp) v
  change firstFundamentalForm F p (conormal F (halfSpaceBasis e) c p)
    (chartFrame ((𝓡∂ 2).transContinuousLinearEquiv e) c p v) = 0
  rw [hframe]
  exact conormal_orthogonal_tangent F (halfSpaceBasis e) c p hp v hv'

/-- The physical conormal covector reading is the stated linear combination
of the two actual chart readings. This is an algebraic identity for any covector. -/
theorem covector_conormal_eq_chart_readings (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (ℓ : TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →ₗ[ℝ] ℝ) :
    ℓ (conormal F (halfSpaceBasis e) c p) =
      conormalCoeff F (halfSpaceBasis e) c 0 p *
        ℓ (chartFrameFib ((𝓡∂ 2).transContinuousLinearEquiv e) c p (halfSpaceBasis e 0)) +
      conormalCoeff F (halfSpaceBasis e) c 1 p *
        ℓ (chartFrameFib ((𝓡∂ 2).transContinuousLinearEquiv e) c p (halfSpaceBasis e 1)) := by
  rw [covector_conormal, axis_eq_chartFrame e c p hp 0, axis_eq_chartFrame e c p hp 1]

end SteklovLean.HigherCodimensionFullChartMetricConormal

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateFrame_apply_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateFrame_apply_eq_repr

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.axis_eq_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.axis_eq_chartFrame

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateConormal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateConormal_apply

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateConormal_normal_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.coordinateConormal_normal_neg

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.conormal_orthogonal_boundary_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.conormal_orthogonal_boundary_direction

/-- info: 'SteklovLean.HigherCodimensionFullChartMetricConormal.covector_conormal_eq_chart_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionFullChartMetricConormal.covector_conormal_eq_chart_readings

end AxiomCheck
