module

public import SteklovLean.FullChartFiniteBoundaryCover
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.ImmersionFluxPositive
public import SteklovLean.MinimalConjugateMetric
public import SteklovLean.BoundaryWeakFluxL2

@[expose] public section

/-!
# A boundary-preserving normalizer for the frozen geometric flux

At the marked boundary point of every physical patch, the genuine flux
matrix is symmetric positive definite and has determinant one.  The explicit
triangular matrix from `ConjugateMetricMatrix.boundaryNormalizer` fixes the
normal coordinate and turns this frozen matrix into the identity after the
Jacobian normalization.  This is the constant change of variables needed
before odd reflection; it avoids assuming that the original chart axes are
orthogonal at the boundary.
-/

noncomputable section

open Bundle Manifold Set Module Matrix
open scoped ContDiff Manifold Topology BigOperators Matrix

namespace SteklovLean.FullChartBoundaryFrozenNormalizer

open ImmersionCoordinates BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open ImmersionFluxDerivatives MinimalConjugateMetric
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The actual area-weighted inverse metric frozen at the marked boundary
point of a finite physical patch. -/
def frozenBoundaryFluxMatrix (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fluxMatrix F (halfSpaceBasis e) (C.centres P.chartIndex)
    ((extChartAt I (C.centres P.chartIndex)).symm P.modelPoint)

/-- The actual variable flux matrix at a point of the extended chart target. -/
def boundaryFluxMatrixAt (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) (y : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fluxMatrix F (halfSpaceBasis e) (C.centres P.chartIndex)
    ((extChartAt I (C.centres P.chartIndex)).symm y)

/-- The variable boundary coefficient in coordinates normalized at the
marked point of the patch. -/
def normalizedBoundaryFluxMatrix (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) (y : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ConjugateMetricMatrix.boundaryNormalizedMatrix
    (frozenBoundaryFluxMatrix e C F P) (boundaryFluxMatrixAt e C F P y)

/-- Every genuine variable flux entry is continuous on the full extended
chart target, including its model boundary. -/
theorem boundaryFluxMatrixAt_apply_continuousOn
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (i j : Fin 2) :
    ContinuousOn (fun y ↦ boundaryFluxMatrixAt e C F P y i j)
      (extChartAt I (C.centres P.chartIndex)).target := by
  exact BoundaryWeakFluxL2.continuousOn_coefficient (halfSpaceBasis e) F
    (C.centres P.chartIndex) i j

/-- Each normalized variable coefficient remains continuous up to the
physical boundary of the chart. -/
theorem normalizedBoundaryFluxMatrix_apply_continuousOn
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (i j : Fin 2) :
    ContinuousOn (fun y ↦ normalizedBoundaryFluxMatrix e C F P y i j)
      (extChartAt I (C.centres P.chartIndex)).target := by
  let A₀ := frozenBoundaryFluxMatrix e C F P
  let B := ConjugateMetricMatrix.boundaryNormalizer A₀
  have hkl (k l : Fin 2) : ContinuousOn
      (fun y ↦ boundaryFluxMatrixAt e C F P y k l)
      (extChartAt I (C.centres P.chartIndex)).target :=
    boundaryFluxMatrixAt_apply_continuousOn e C F P k l
  change ContinuousOn (fun y ↦
    ((A₀ 0 0)⁻¹ • (B * boundaryFluxMatrixAt e C F P y * B.transpose)) i j) _
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  fun_prop

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem modelPoint_preimage_mem_source
    (C : CountableChartCover (M := M) I) (P : Patch I C) :
    (extChartAt I (C.centres P.chartIndex)).symm P.modelPoint ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
  simpa only [extChartAt_source] using
    (extChartAt I (C.centres P.chartIndex)).map_target P.modelPoint_mem_target

/-- The frozen boundary flux is symmetric in the original half-space frame. -/
theorem frozenBoundaryFluxMatrix_symm
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    frozenBoundaryFluxMatrix e C F P 1 0 =
      frozenBoundaryFluxMatrix e C F P 0 1 := by
  exact ImmersionChartFluxCalculus.fluxCoeff_symm F (halfSpaceBasis e)
    (C.centres P.chartIndex) _ (modelPoint_preimage_mem_source e C P) 1 0

/-- The determinant-one identity remains valid at the boundary point. -/
theorem frozenBoundaryFluxMatrix_det
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    (frozenBoundaryFluxMatrix e C F P).det = 1 := by
  exact det_fluxMatrix F (halfSpaceBasis e) (C.centres P.chartIndex) _
    (modelPoint_preimage_mem_source e C P)

/-- The normal-normal entry is strictly positive, derived from the original
immersion rather than supplied as an ellipticity hypothesis. -/
theorem frozenBoundaryFluxMatrix_zero_zero_pos
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    0 < frozenBoundaryFluxMatrix e C F P 0 0 := by
  let p := (extChartAt I (C.centres P.chartIndex)).symm P.modelPoint
  have hunit : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hq := ImmersionFluxPositive.quadratic_pos F (halfSpaceBasis e)
    (C.centres P.chartIndex) p (modelPoint_preimage_mem_source e C P)
    (![1, 0] : Fin 2 → ℝ) hunit
  simpa [Fin.sum_univ_two, frozenBoundaryFluxMatrix, fluxMatrix,
    ImmersionFluxDerivatives.fluxCoeff, p] using hq

/-- The explicit triangular normalizer preserves the boundary normal
coordinate and makes the frozen geometric operator conformally Euclidean. -/
theorem boundaryNormalizer_transformed
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    let A := frozenBoundaryFluxMatrix e C F P
    ConjugateMetricMatrix.boundaryNormalizer A * A *
        (ConjugateMetricMatrix.boundaryNormalizer A).transpose =
      A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ConjugateMetricMatrix.boundaryNormalizer_transformed _
    (frozenBoundaryFluxMatrix_symm e C F P)
    (frozenBoundaryFluxMatrix_det e C F P)

/-- After division by its positive Jacobian, the transformed boundary
principal matrix is exactly the identity. -/
theorem boundaryNormalizer_normalized
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    let A := frozenBoundaryFluxMatrix e C F P
    (A 0 0)⁻¹ • (ConjugateMetricMatrix.boundaryNormalizer A * A *
        (ConjugateMetricMatrix.boundaryNormalizer A).transpose) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ConjugateMetricMatrix.boundaryNormalizer_normalized _
    (frozenBoundaryFluxMatrix_symm e C F P)
    (frozenBoundaryFluxMatrix_det e C F P)
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

/-- At the marked point the normalized variable coefficient is exactly the
identity matrix. -/
theorem normalizedBoundaryFluxMatrix_modelPoint
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    normalizedBoundaryFluxMatrix e C F P P.modelPoint =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact boundaryNormalizer_normalized e C F P

/-- Exact transformed coefficient-error formula on the genuine boundary
patch.  It reduces smallness after normalization to smallness of the four
original geometric flux coefficients. -/
theorem normalizedBoundaryFluxMatrix_sub_one
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (y : E) :
    normalizedBoundaryFluxMatrix e C F P y -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      let A₀ := frozenBoundaryFluxMatrix e C F P
      (A₀ 0 0)⁻¹ •
        (ConjugateMetricMatrix.boundaryNormalizer A₀ *
          (boundaryFluxMatrixAt e C F P y - A₀) *
            (ConjugateMetricMatrix.boundaryNormalizer A₀).transpose) := by
  exact ConjugateMetricMatrix.boundaryNormalizedMatrix_sub_one _ _
    (frozenBoundaryFluxMatrix_symm e C F P)
    (frozenBoundaryFluxMatrix_det e C F P)
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

/-- One entrywise oscillation bound for the original geometric flux gives
one explicit entrywise bound for the normalized coefficient matrix. -/
theorem norm_normalizedBoundaryFluxMatrix_sub_one_apply_le
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (y : E) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F P y k l -
        frozenBoundaryFluxMatrix e C F P k l‖ ≤ ε)
    (i j : Fin 2) :
    ‖(normalizedBoundaryFluxMatrix e C F P y -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j‖ ≤
      ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F P) * ε := by
  exact ConjugateMetricMatrix.norm_boundaryNormalizedMatrix_sub_one_apply_le
    _ _ (frozenBoundaryFluxMatrix_symm e C F P)
      (frozenBoundaryFluxMatrix_det e C F P)
      (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)
      ε hε hclose i j

/-- The same normalizer as a continuous linear equivalence of the coordinate
plane. Finite dimensionality supplies continuity of the algebraic inverse. -/
noncomputable def boundaryNormalizerEquiv
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) : CoordinatePlane ≃L[ℝ] CoordinatePlane :=
  (ConjugateMetricMatrix.boundaryNormalizerLinearEquiv
    (frozenBoundaryFluxMatrix e C F P)
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F P).ne').toContinuousLinearEquiv

@[simp] theorem boundaryNormalizerEquiv_apply_zero
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (x : CoordinatePlane) :
    boundaryNormalizerEquiv e C F P x 0 = x 0 := by
  exact ConjugateMetricMatrix.boundaryNormalizerLinearEquiv_apply_zero _
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F P).ne' x

/-- Hence the normalized coordinates preserve the closed upper half-plane
exactly, so zero-trace odd reflection can be performed after this change. -/
theorem boundaryNormalizerEquiv_image_upperHalfPlane
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    boundaryNormalizerEquiv e C F P '' upperHalfPlane = upperHalfPlane := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [upperHalfPlane, Set.mem_ofPred_eq,
      boundaryNormalizerEquiv_apply_zero] using hx
  · intro hy
    let L := boundaryNormalizerEquiv e C F P
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    have hzero : L (L.symm y) 0 = y 0 := congrArg (fun z ↦ z 0) (L.apply_symm_apply y)
    have hpre : L.symm y 0 = y 0 := by
      rw [← hzero]
      exact (boundaryNormalizerEquiv_apply_zero e C F P (L.symm y)).symm
    simpa only [upperHalfPlane, Set.mem_ofPred_eq, hpre] using hy

/-- On the boundary line the triangular normalizer is exactly positive
tangential scaling by the frozen normal-normal flux entry. -/
@[simp] theorem boundaryNormalizerEquiv_apply_boundaryPoint
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (t : ℝ) :
    boundaryNormalizerEquiv e C F P (boundaryPoint t) =
      boundaryPoint (frozenBoundaryFluxMatrix e C F P 0 0 * t) := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      ConjugateMetricMatrix.boundaryNormalizer, ConjugateMetricMatrix.conjugateRows,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, boundaryPoint]

/-- The inverse normalizer therefore restricts to reciprocal tangential
scaling on the boundary line. -/
@[simp] theorem boundaryNormalizerEquiv_symm_boundaryPoint
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) (t : ℝ) :
    (boundaryNormalizerEquiv e C F P).symm (boundaryPoint t) =
      boundaryPoint (t / frozenBoundaryFluxMatrix e C F P 0 0) := by
  apply (boundaryNormalizerEquiv e C F P).injective
  rw [(boundaryNormalizerEquiv e C F P).apply_symm_apply,
    boundaryNormalizerEquiv_apply_boundaryPoint]
  congr 1
  field_simp [ne_of_gt (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)]

/-- The inverse image of the target normal axis under the triangular
normalizer.  This is the first row of the inverse-coordinate chain rule. -/
@[simp] theorem boundaryNormalizerEquiv_symm_coordinateAxis_zero
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    (boundaryNormalizerEquiv e C F P).symm (coordinateAxis 0) =
      coordinateAxis 0 +
        (frozenBoundaryFluxMatrix e C F P 1 0 /
          frozenBoundaryFluxMatrix e C F P 0 0) • coordinateAxis 1 := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      coordinateAxis]

/-- The inverse image of the target tangential axis under the triangular
normalizer.  It has no normal component, which is what preserves the zero
tangential trace condition before odd reflection. -/
@[simp] theorem boundaryNormalizerEquiv_symm_coordinateAxis_one
    (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
    (P : Patch I C) :
    (boundaryNormalizerEquiv e C F P).symm (coordinateAxis 1) =
      (frozenBoundaryFluxMatrix e C F P 0 0)⁻¹ • coordinateAxis 1 := by
  ext i
  fin_cases i <;>
    simp [boundaryNormalizerEquiv, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
      coordinateAxis]

end SteklovLean.FullChartBoundaryFrozenNormalizer

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizer_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizer_normalized

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.normalizedBoundaryFluxMatrix_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.normalizedBoundaryFluxMatrix_sub_one

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.norm_normalizedBoundaryFluxMatrix_sub_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.norm_normalizedBoundaryFluxMatrix_sub_one_apply_le

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_apply_boundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_apply_boundaryPoint

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_boundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_boundaryPoint

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_coordinateAxis_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_coordinateAxis_zero

/-- info: 'SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_coordinateAxis_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv_symm_coordinateAxis_one
