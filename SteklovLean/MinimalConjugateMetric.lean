module

public import SteklovLean.MinimalCoordinateConjugate
public import SteklovLean.ConjugateMetricMatrix

@[expose] public section

/-! # Exact transformed metric of the original coordinate/conjugate pair

These matrices consist of the original induced area-weighted inverse Gram
coefficients and the actual ordinary scalar derivatives. Their normalized
transformation is the identity; no replacement of the original metric is assumed.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators Matrix
namespace SteklovLean.MinimalConjugateMetric
open ImmersionCoordinates ImmersionChartFlux ImmersionFluxDerivatives
open ImmersionChartConormal MinimalCoordinateChartFlux ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The original induced area-weighted inverse metric as a matrix. -/
def fluxMatrix (p : M) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ fluxCoeff F b c i j p

/-- The actual area factor makes the two-dimensional coefficient determinant
exactly one on the valid chart source. -/
theorem det_fluxMatrix (p : M) (hp : p ∈ (chartAt H c).source) :
    (fluxMatrix F b c p).det = 1 := by
  have ha := area_pos F b c p hp
  have hs := area_sq F b c p hp
  rw [det_gram] at hs
  simp only [Matrix.det_fin_two, fluxMatrix]
  simp_rw [fluxCoeff_eq_adjugate_div F b c p hp]
  simp [Matrix.adjugate_fin_two, gram, metricCoeff_symm F b c p 1 0]
  field_simp [ha.ne']
  nlinarith only [hs]

/-- Rows are the ordinary derivatives of the original ambient coordinate and
the given conjugate scalar, in the same original chart basis. -/
def derivativeMatrix (a : Fin 3) (v : E → ℝ) (z : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0),
     fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1);
     fderiv ℝ v z (b 0), fderiv ℝ v z (b 1)]

variable [FiniteDimensional ℝ E]

/-- The constructed conjugate derivative is exactly the second row required
by the metric identity. -/
theorem derivativeMatrix_eq_conjugateRows (a : Fin 3) {v : E → ℝ} {z : E}
    (hv : HasFDerivAt v
      (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z) :
    derivativeMatrix F b c a v z = ConjugateMetricMatrix.conjugateRows
      (fluxMatrix F b c ((extChartAt I c).symm z))
      (fun i ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b i)) := by
  rw [derivativeMatrix, hv.fderiv]
  simp [PlanarFluxPrimitive.rotatedForm_apply, coordinateFlux, Fin.sum_univ_two,
    ConjugateMetricMatrix.conjugateRows, fluxMatrix]

/-- The genuine inverse metric transforms conformally, with exactly the
signed determinant of the actual coordinate/conjugate differential. -/
theorem transformed_fluxMatrix (a : Fin 3) {v : E → ℝ} {z : E} (hz : z ∈ chartU I c)
    (hv : HasFDerivAt v
      (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z) :
    derivativeMatrix F b c a v z * fluxMatrix F b c ((extChartAt I c).symm z) *
      (derivativeMatrix F b c a v z).transpose =
        (derivativeMatrix F b c a v z).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  rw [derivativeMatrix_eq_conjugateRows F b c a hv]
  exact ConjugateMetricMatrix.transformed_matrix _ _
    (ImmersionChartFluxCalculus.fluxCoeff_symm F b c _ hp 1 0)
    (det_fluxMatrix F b c _ hp)

/-- With positive Jacobian, the coefficient matrix after the actual Jacobian
normalization is exactly the identity matrix. -/
theorem normalized_transformed_fluxMatrix (a : Fin 3) {v : E → ℝ} {z : E}
    (hz : z ∈ chartU I c)
    (hv : HasFDerivAt v
      (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z)
    (hj : 0 < (derivativeMatrix F b c a v z).det) :
    (derivativeMatrix F b c a v z).det⁻¹ •
      (derivativeMatrix F b c a v z * fluxMatrix F b c ((extChartAt I c).symm z) *
        (derivativeMatrix F b c a v z).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [transformed_fluxMatrix F b c a hz hv, smul_smul, inv_mul_cancel₀ hj.ne', one_smul]

end SteklovLean.MinimalConjugateMetric

/-- info: 'SteklovLean.MinimalConjugateMetric.fluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.fluxMatrix

/-- info: 'SteklovLean.MinimalConjugateMetric.det_fluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.det_fluxMatrix

/-- info: 'SteklovLean.MinimalConjugateMetric.derivativeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.derivativeMatrix

/-- info: 'SteklovLean.MinimalConjugateMetric.derivativeMatrix_eq_conjugateRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.derivativeMatrix_eq_conjugateRows

/-- info: 'SteklovLean.MinimalConjugateMetric.transformed_fluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.transformed_fluxMatrix

/-- info: 'SteklovLean.MinimalConjugateMetric.normalized_transformed_fluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConjugateMetric.normalized_transformed_fluxMatrix
