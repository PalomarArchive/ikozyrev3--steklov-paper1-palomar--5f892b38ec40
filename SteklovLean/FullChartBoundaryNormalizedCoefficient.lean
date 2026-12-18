module

public import SteklovLean.FullChartBoundaryFrozenNormalizer
public import SteklovLean.HalfSpaceOddCoefficientExtension
public import SteklovLean.FullChartBoundaryH2Rellich
public import SteklovLean.L2CoefficientFreezing

@[expose] public section

/-!
# Measurable normalized boundary coefficients on the whole plane

The genuine geometric flux is pulled through the centered boundary chart
and its frozen normalizer.  It is set equal to the identity outside the
compact patch buffer, reflected with the parity required by an odd
Dirichlet extension, and finally identified with the standard Euclidean
plane used by the Fourier estimate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology Matrix

namespace SteklovLean.FullChartBoundaryNormalizedCoefficient

open ImmersionCoordinates BoundaryInteriorAtlas AffineHaarWeakTransport
open FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartBoundaryFrozenNormalizer HalfSpaceW22Extension
open HalfSpaceOddCoefficientExtension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

def centeredChart (P : Patch I C) : E ≃ₜ CoordinatePlane :=
  affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)

def normalizedBuffer (P : Patch I C) : Set CoordinatePlane :=
  let T := centeredChart e C P
  let L := boundaryNormalizerEquiv e C F P
  affine L 0 '' (T '' P.buffer)

theorem normalizedBuffer_compact (P : Patch I C) :
    IsCompact (normalizedBuffer e C F P) := by
  exact (P.compact_buffer.image (centeredChart e C P).continuous).image
    (affine (boundaryNormalizerEquiv e C F P) 0).continuous

/-- Pull the normalized geometric matrix back to centered normalized
coordinates and set it equal to the identity off the compact buffer. -/
def supportedUpperCoefficient (P : Patch I C) (i j : Fin 2)
    (y : CoordinatePlane) : ℝ :=
  by
    classical
    exact if y ∈ normalizedBuffer e C F P then
      normalizedBoundaryFluxMatrix e C F P
        ((centeredChart e C P).symm
          ((boundaryNormalizerEquiv e C F P).symm y)) i j
    else (1 : Matrix (Fin 2) (Fin 2) ℝ) i j

theorem measurable_supportedUpperCoefficient (P : Patch I C) (i j : Fin 2) :
    Measurable (supportedUpperCoefficient e C F P i j) := by
  let T := centeredChart e C P
  let L := boundaryNormalizerEquiv e C F P
  let S := normalizedBuffer e C F P
  have hmap : MapsTo (fun y : CoordinatePlane ↦ T.symm (L.symm y)) S P.buffer := by
    rintro y ⟨q, ⟨z, hz, rfl⟩, rfl⟩
    change T.symm (L.symm (affine L 0 (T z))) ∈ P.buffer
    rw [affine_apply, add_zero, L.symm_apply_apply, T.symm_apply_apply]
    exact hz
  have hcont : ContinuousOn
      (fun y : CoordinatePlane ↦ normalizedBoundaryFluxMatrix e C F P
        (T.symm (L.symm y)) i j) S :=
    (normalizedBoundaryFluxMatrix_apply_continuousOn e C F P i j).comp
      (T.symm.continuous.comp L.symm.continuous).continuousOn
      (fun y hy ↦ P.buffer_subset_target (hmap hy))
  classical
  exact hcont.measurable_piecewise continuousOn_const
    (normalizedBuffer_compact e C F P).measurableSet

/-- Whole-plane normalized coefficient with the parity complementary to
the odd scalar Hessian. -/
def wholePlaneCoefficient (P : Patch I C) (i j : Fin 2) :
    CoordinatePlane → ℝ :=
  reflectedCoefficient (supportedUpperCoefficient e C F P) i j

theorem measurable_wholePlaneCoefficient (P : Patch I C) (i j : Fin 2) :
    Measurable (wholePlaneCoefficient e C F P i j) := by
  exact measurable_reflectedCoefficient _
    (fun k l ↦ measurable_supportedUpperCoefficient e C F P k l) i j

/-- The coefficient on the standard Euclidean plane used by the Fourier
multiplier estimate. -/
def standardCoefficient (P : Patch I C) (i j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  wholePlaneCoefficient e C F P i j ∘
    FullChartBoundaryH2Rellich.planeEquiv.symm

theorem standardCoefficient_aestronglyMeasurable
    (P : Patch I C) (i j : Fin 2) :
    AEStronglyMeasurable (standardCoefficient e C F P i j) volume := by
  exact ((measurable_wholePlaneCoefficient e C F P i j).comp
    FullChartBoundaryH2Rellich.planeEquiv.symm.continuous.measurable).aestronglyMeasurable

/-- Small oscillation of the four original flux entries on the physical
buffer gives a global standard-plane bound from the identity.  Outside the
buffer the coefficient was defined to equal the identity, and coefficient
reflection preserves the same bound. -/
theorem norm_standardCoefficient_sub_one_apply_le
    (P : Patch I C) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ y ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F P y k l -
        frozenBoundaryFluxMatrix e C F P k l‖ ≤ ε)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ‖standardCoefficient e C F P i j x -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j‖ ≤
      ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F P) * ε := by
  let T := centeredChart e C P
  let L := boundaryNormalizerEquiv e C F P
  let a := supportedUpperCoefficient e C F P
  let η := FullChartBoundaryH2Rellich.planeEquiv.symm x
  let ηU := if 0 ≤ η 0 then η else normalRescale 1 η
  have hupper : ∀ k l : Fin 2,
      ‖a k l ηU - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l‖ ≤
        ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F P) * ε := by
    intro k l
    by_cases hm : ηU ∈ normalizedBuffer e C F P
    · have hm' := hm
      obtain ⟨q, ⟨y, hy, hTy⟩, hLq⟩ := hm'
      have hpre : T.symm (L.symm ηU) = y := by
        have hLq' : L q = ηU := by simpa [affine_apply] using hLq
        rw [← hLq', L.symm_apply_apply, ← hTy, T.symm_apply_apply]
      rw [show a k l ηU = normalizedBoundaryFluxMatrix e C F P y k l by
        dsimp [a, supportedUpperCoefficient]
        rw [if_pos hm, hpre]]
      simpa only [Matrix.sub_apply] using
        norm_normalizedBoundaryFluxMatrix_sub_one_apply_le e C F P y ε hε
          (hclose y hy) k l
    · dsimp [a, supportedUpperCoefficient]
      rw [if_neg hm]
      simp
      exact mul_nonneg
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _) hε
  have H := norm_reflectedCoefficient_sub_one_apply_le a η
    (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C F P) * ε) hupper i j
  exact H

/-- The measurable reflected coefficient contracts any standard-plane L2
Hessian to an actual L2 class.  Its distance from the identity contraction
has the exact bound required for coefficient-error absorption. -/
theorem exists_standardVariableReading
    (P : Patch I C) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ y ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F P y k l -
        frozenBoundaryFluxMatrix e C F P k l‖ ≤ ε)
    (second : Fin 2 → Fin 2 →
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∃ R : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (R : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (fun x ↦ ∑ ij : Fin 2 × Fin 2,
          standardCoefficient e C F P ij.1 ij.2 x * second ij.1 ij.2 x) ∧
      ‖R - L2CoefficientFreezing.frozenRealReading
          (1 : Matrix (Fin 2) (Fin 2) ℝ) second‖ ≤
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F P) * ε) *
            ∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖ := by
  let a := standardCoefficient e C F P
  let ha : ∀ i j, AEStronglyMeasurable (a i j) volume :=
    fun i j ↦ standardCoefficient_aestronglyMeasurable e C F P i j
  let ε' := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
    (frozenBoundaryFluxMatrix e C F P) * ε
  have hε' : 0 ≤ ε' := mul_nonneg
    (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _) hε
  have hbound : ∀ i j, ∀ᵐ x ∂volume,
      second i j x = 0 ∨
        ‖a i j x - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j‖ ≤ ε' := by
    intro i j
    exact Filter.Eventually.of_forall fun x ↦ Or.inr
      (norm_standardCoefficient_sub_one_apply_le e C F P ε hε hclose x i j)
  let R := L2CoefficientFreezing.variableReading a ha
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ε' hε' second hbound
  refine ⟨R, ?_, ?_⟩
  · exact L2CoefficientFreezing.variableReading_coe_ae a ha
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ε' hε' second hbound
  · exact L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le
      a ha (1 : Matrix (Fin 2) (Fin 2) ℝ) ε' hε' second hbound

end SteklovLean.FullChartBoundaryNormalizedCoefficient

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryNormalizedCoefficient.standardCoefficient_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedCoefficient.standardCoefficient_aestronglyMeasurable

/-- info: 'SteklovLean.FullChartBoundaryNormalizedCoefficient.norm_standardCoefficient_sub_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedCoefficient.norm_standardCoefficient_sub_one_apply_le

/-- info: 'SteklovLean.FullChartBoundaryNormalizedCoefficient.exists_standardVariableReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedCoefficient.exists_standardVariableReading

end AxiomCheck
