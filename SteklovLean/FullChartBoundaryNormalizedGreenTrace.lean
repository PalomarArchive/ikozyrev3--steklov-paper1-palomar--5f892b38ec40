module

public import SteklovLean.FullChartBoundaryFrozenNormalizer
public import SteklovLean.BoundaryMatrixGreenTransport
public import SteklovLean.WholePlaneWeakW22LinearTransport
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

/-!
# Boundary traces after frozen normalization

The frozen triangular normalizer must be applied to the upper-half-plane
Green jet before odd continuation.  This file records its inverse-coordinate
coefficients and the resulting trace transformation.  In particular, the
zero Dirichlet and zero tangential traces needed at the odd seam survive the
normalization. All analytic proofs are delegated to the matrix-only
`BoundaryMatrixGreenTransport`; the original public statements are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Module Matrix MeasureTheory Function
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal

namespace SteklovLean.FullChartBoundaryNormalizedGreenTrace

open AffineHaarWeakTransport
open FullChartBoundaryFrozenNormalizer
open ImmersionCoordinates BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open ImmersionFluxDerivatives MinimalConjugateMetric
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open WholePlaneWeakW22LinearTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

variable
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

include e C F

@[simp] theorem inverseCoeff_zero_zero (P : Patch I C) :
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) 0 0 = 1 := by
  exact SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_zero_zero
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

@[simp] theorem inverseCoeff_zero_one (P : Patch I C) :
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) 0 1 =
      frozenBoundaryFluxMatrix (M := M) e C F P 1 0 /
        frozenBoundaryFluxMatrix (M := M) e C F P 0 0 := by
  exact SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_zero_one
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

@[simp] theorem inverseCoeff_one_zero (P : Patch I C) :
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) 1 0 = 0 := by
  exact SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_one_zero
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

@[simp] theorem inverseCoeff_one_one (P : Patch I C) :
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) 1 1 =
      (frozenBoundaryFluxMatrix (M := M) e C F P 0 0)⁻¹ := by
  exact SteklovLean.BoundaryMatrixGreenTransport.inverseCoeff_one_one
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

/-- Common boundary factor: the inverse bulk Haar factor followed by the
inverse positive tangential dilation along the boundary line. -/
def normalizedTraceScale (P : Patch I C) : ℝ :=
  ((haarFactor (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv (M := M) e C F P)).toReal *
    frozenBoundaryFluxMatrix (M := M) e C F P 0 0)⁻¹

def normalizedValueTrace {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) : ℝ → ℝ :=
  fun t ↦ normalizedTraceScale (M := M) e C F P *
    G.valueTrace (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0)

def normalizedFirstTrace {f : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) (i : Fin 2) : ℝ → ℝ :=
  fun t ↦ normalizedTraceScale (M := M) e C F P *
    (inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 0 *
        G.firstTrace 0 (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0) +
      inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 1 *
        G.firstTrace 1 (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0))

/-- Upper-half-plane value after applying the frozen normalizer, before any
reflection across the boundary. -/
def normalizedUpperValue (P : Patch I C) (f : CoordinatePlane → ℝ) :
    CoordinatePlane → ℝ :=
  f ∘ (affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm

/-- First target-coordinate slots obtained by the inverse-coordinate chain
rule on the still one-sided Green jet. -/
def normalizedUpperFirst (P : Patch I C)
    (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  fun y ↦
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 0 *
        g 0 ((affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm y) +
      inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 1 *
        g 1 ((affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm y)

/-- Ordered second target-coordinate slots.  No Hessian symmetry is used. -/
def normalizedUpperSecond (P : Patch I C)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2) :
    CoordinatePlane → ℝ :=
  fun y ↦ transformedSecondValue
    (boundaryNormalizerEquiv (M := M) e C F P)
    (fun k l ↦ h k l
      ((affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm y)) i j

/-- Recombining a normalized one-sided Hessian with the inverse normalizer
recovers every original ordered component at the corresponding point. -/
theorem transformedSecondValue_symm_normalizedUpperSecond
    (P : Patch I C) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) (k l : Fin 2) :
    transformedSecondValue (boundaryNormalizerEquiv (M := M) e C F P).symm
      (fun i j ↦ normalizedUpperSecond (M := M) e C F P h i j
        (boundaryNormalizerEquiv (M := M) e C F P x)) k l = h k l x := by
  exact SteklovLean.BoundaryMatrixGreenTransport.transformedSecondValue_symm_normalizedUpperSecond
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) h x k l

private theorem normalized_image_upper (P : Patch I C) :
    affine (boundaryNormalizerEquiv (M := M) e C F P) 0 '' upperHalfPlane =
      upperHalfPlane := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalized_image_upper
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

theorem normalizedUpperValue_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) :
    MemLp (normalizedUpperValue (M := M) e C F P f) 2
      (volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperValue_memLp
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G

theorem normalizedUpperFirst_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) (i : Fin 2) :
    MemLp (normalizedUpperFirst (M := M) e C F P g i) 2
      (volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperFirst_memLp
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G i

theorem normalizedUpperSecond_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) (i j : Fin 2) :
    MemLp (normalizedUpperSecond (M := M) e C F P h i j) 2
      (volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperSecond_memLp
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G i j

private theorem div_quasiMeasurePreserving (P : Patch I C) :
    Measure.QuasiMeasurePreserving
      (fun t : ℝ ↦ t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0)
      volume volume := by
  exact SteklovLean.BoundaryMatrixGreenTransport.div_quasiMeasurePreserving
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

private theorem memLp_comp_div
    (P : Patch I C) {q : ℝ → ℝ} (hq : MemLp q 2 volume) :
    MemLp (fun t ↦ q (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0))
      2 volume := by
  exact SteklovLean.BoundaryMatrixGreenTransport.memLp_comp_div
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) hq

theorem normalizedValueTrace_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) :
    MemLp (normalizedValueTrace (M := M) e C F P G) 2 volume := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_memLp
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G

theorem normalizedFirstTrace_memLp
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) (i : Fin 2) :
    MemLp (normalizedFirstTrace (M := M) e C F P G i) 2 volume := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_memLp
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G i

def normalizerPullbackTest (P : Patch I C) (φ : CoordinatePlane → ℝ) :
    CoordinatePlane → ℝ :=
  φ ∘ affine (boundaryNormalizerEquiv (M := M) e C F P) 0

/-- Exact boundary change of variables.  The normalized trace contains the
inverse bulk Haar factor and the reciprocal boundary dilation; after
integration, the latter is canceled by the positive tangential Jacobian. -/
theorem boundaryPairing_rescaled_normalizer
    (P : Patch I C) (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) :
    boundaryPairing
        (fun t ↦ normalizedTraceScale (M := M) e C F P *
          trace (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0)) φ =
      normalizedTraceScale (M := M) e C F P *
        frozenBoundaryFluxMatrix (M := M) e C F P 0 0 *
          boundaryPairing trace
            (fun x ↦ φ (boundaryNormalizerEquiv (M := M) e C F P x)) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_rescaled_normalizer
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) trace φ

/-- After multiplying by the bulk Haar factor, the normalized boundary
pairing is exactly the old pairing against the pulled-back test. -/
theorem haarFactor_mul_boundaryPairing_rescaled_normalizer
    (P : Patch I C) (trace : ℝ → ℝ) (φ : CoordinatePlane → ℝ) :
    (haarFactor (volume : Measure CoordinatePlane) volume
        (boundaryNormalizerEquiv (M := M) e C F P)).toReal *
      boundaryPairing
        (fun t ↦ normalizedTraceScale (M := M) e C F P *
          trace (t / frozenBoundaryFluxMatrix (M := M) e C F P 0 0)) φ =
      boundaryPairing trace
        (normalizerPullbackTest (M := M) e C F P φ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.haarFactor_mul_boundaryPairing_rescaled_normalizer
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) trace φ

/-- Restricted bulk integrals acquire exactly the Haar factor under the
boundary normalizer, whose affine image of the upper half-plane is itself. -/
theorem integral_mul_comp_normalizer
    (P : Patch I C) (q r : CoordinatePlane → ℝ) :
    (∫ x, q x * r
        (affine (boundaryNormalizerEquiv (M := M) e C F P) 0 x)
        ∂(volume.restrict upperHalfPlane)) =
      (haarFactor (volume : Measure CoordinatePlane) volume
        (boundaryNormalizerEquiv (M := M) e C F P)).toReal *
      ∫ y, q ((affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm y) *
        r y ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.integral_mul_comp_normalizer
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) q r

/-- The two coordinate Green identities combine into the identity for an
arbitrary constant coordinate direction. -/
theorem UpperGreenW22Data.firstGreen_linear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (c₀ c₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, f x * (c₀ * fderiv ℝ φ x (coordinateAxis 0) +
        c₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -c₀ * boundaryPairing G.valueTrace φ -
        ∫ x, (c₀ * g 0 x + c₁ * g 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.firstGreen_linear G c₀ c₁ φ hφ hφc

theorem boundaryPairing_linear
    (b₀ b₁ : ℝ → ℝ) (hb₀ : MemLp b₀ 2 volume) (hb₁ : MemLp b₁ 2 volume)
    (c₀ c₁ : ℝ) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    boundaryPairing (fun t ↦ c₀ * b₀ t + c₁ * b₁ t) φ =
      c₀ * boundaryPairing b₀ φ + c₁ * boundaryPairing b₁ φ := by
  exact SteklovLean.BoundaryMatrixGreenTransport.boundaryPairing_linear b₀ b₁ hb₀ hb₁ c₀ c₁ φ hφ hφc

/-- Second Green in a constant combination of the two derivative
directions, with the first slot held fixed. -/
theorem UpperGreenW22Data.secondGreen_linear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (k : Fin 2) (d₀ d₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, g k x * (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
        d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -d₀ * boundaryPairing (G.firstTrace k) φ -
        ∫ x, (d₀ * h k 0 x + d₁ * h k 1 x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_linear G k d₀ d₁ φ hφ hφc

/-- Bilinear inverse-coordinate recombination of the second Green identity.
The first coefficients recombine the differentiated slot and the second
coefficients recombine the test direction. -/
theorem UpperGreenW22Data.secondGreen_bilinear
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) (c₀ c₁ d₀ d₁ : ℝ)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, (c₀ * g 0 x + c₁ * g 1 x) *
        (d₀ * fderiv ℝ φ x (coordinateAxis 0) +
          d₁ * fderiv ℝ φ x (coordinateAxis 1))
        ∂(volume.restrict upperHalfPlane)) =
      -d₀ * boundaryPairing
          (fun t ↦ c₀ * G.firstTrace 0 t + c₁ * G.firstTrace 1 t) φ -
        ∫ x, (d₀ * (c₀ * h 0 0 x + c₁ * h 1 0 x) +
          d₁ * (c₀ * h 0 1 x + c₁ * h 1 1 x)) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.UpperGreenW22Data.secondGreen_bilinear G c₀ c₁ d₀ d₁ φ hφ hφc

theorem contDiff_normalizerPullbackTest
    (P : Patch I C) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (normalizerPullbackTest (M := M) e C F P φ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.contDiff_normalizerPullbackTest
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) hφ

theorem hasCompactSupport_normalizerPullbackTest
    (P : Patch I C) {φ : CoordinatePlane → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (normalizerPullbackTest (M := M) e C F P φ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.hasCompactSupport_normalizerPullbackTest
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) hφ

theorem fderiv_normalizerPullbackTest_axis
    (P : Patch I C) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (k : Fin 2) :
    fderiv ℝ (normalizerPullbackTest (M := M) e C F P φ) x (coordinateAxis k) =
      fderiv ℝ φ
        (affine (boundaryNormalizerEquiv (M := M) e C F P) 0 x)
        (boundaryNormalizerEquiv (M := M) e C F P (coordinateAxis k)) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.fderiv_normalizerPullbackTest_axis
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) hφ x k

/-- The inverse-coordinate coefficients turn the two old directional
derivatives of the pulled-back test into the target coordinate derivative. -/
theorem recombine_pullbackTest_fderiv
    (P : Patch I C) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (i : Fin 2) :
    inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 0 *
        fderiv ℝ (normalizerPullbackTest (M := M) e C F P φ) x (coordinateAxis 0) +
      inverseCoeff (boundaryNormalizerEquiv (M := M) e C F P) i 1 *
        fderiv ℝ (normalizerPullbackTest (M := M) e C F P φ) x (coordinateAxis 1) =
      fderiv ℝ φ
        (affine (boundaryNormalizerEquiv (M := M) e C F P) 0 x)
        (coordinateAxis i) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.recombine_pullbackTest_fderiv
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) hφ x i

/-- The first Green identity survives the frozen normalization with the
rescaled value trace and inverse-coordinate first slots. -/
theorem normalized_firstGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h)
    (i : Fin 2) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ y, normalizedUpperValue (M := M) e C F P f y *
        fderiv ℝ φ y (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          boundaryPairing (normalizedValueTrace (M := M) e C F P G) φ else 0) -
        ∫ y, normalizedUpperFirst (M := M) e C F P g i y * φ y
          ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalized_firstGreen
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G i φ hφ hφc

/-- The second Green identity survives the frozen normalization, with both
ordered derivative indices recombined and the corresponding first trace. -/
theorem normalized_secondGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h)
    (i j : Fin 2) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ y, normalizedUpperFirst (M := M) e C F P g i y *
        fderiv ℝ φ y (coordinateAxis j) ∂(volume.restrict upperHalfPlane)) =
      -(if j = 0 then
          boundaryPairing (normalizedFirstTrace (M := M) e C F P G i) φ else 0) -
        ∫ y, normalizedUpperSecond (M := M) e C F P h i j y * φ y
          ∂(volume.restrict upperHalfPlane) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalized_secondGreen
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G i j φ hφ hφc

/-- The complete upper-half-plane Green carrier after frozen normalization.
This is the carrier to which odd continuation must be applied. -/
noncomputable def normalizedUpperGreen
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) :
    UpperGreenW22Data
      (normalizedUpperValue (M := M) e C F P f)
      (normalizedUpperFirst (M := M) e C F P g)
      (normalizedUpperSecond (M := M) e C F P h) where
  valueTrace := normalizedValueTrace (M := M) e C F P G
  firstTrace := normalizedFirstTrace (M := M) e C F P G
  value_memLp := normalizedUpperValue_memLp (M := M) e C F P G
  first_memLp := normalizedUpperFirst_memLp (M := M) e C F P G
  second_memLp := normalizedUpperSecond_memLp (M := M) e C F P G
  valueTrace_memLp := normalizedValueTrace_memLp (M := M) e C F P G
  firstTrace_memLp := normalizedFirstTrace_memLp (M := M) e C F P G
  firstGreen := normalized_firstGreen (M := M) e C F P G
  secondGreen := normalized_secondGreen (M := M) e C F P G

/-- A zero Dirichlet trace remains zero after normalization. -/
theorem normalizedValueTrace_zero
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C)
    (G : UpperGreenW22Data f g h)
    (hz : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ)) :
    normalizedValueTrace (M := M) e C F P G =ᵐ[volume] (0 : ℝ → ℝ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedValueTrace_zero
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G hz

/-- Because the inverse normalizer sends the target tangential axis to a
multiple of the old tangential axis, a zero tangential first trace remains
zero. -/
theorem normalizedFirstTrace_one_zero
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C)
    (G : UpperGreenW22Data f g h)
    (hz : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) :
    normalizedFirstTrace (M := M) e C F P G 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedFirstTrace_one_zero
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G hz

/-- The two seam hypotheses needed for odd continuation are inherited from
the original upper Green carrier. -/
theorem normalizedUpperGreen_zero_traces
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) :
    (normalizedUpperGreen (M := M) e C F P G).valueTrace =ᵐ[volume]
        (0 : ℝ → ℝ) ∧
      (normalizedUpperGreen (M := M) e C F P G).firstTrace 1 =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_traces
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G hv ht

private theorem affineNormalizerSymm_quasiMeasurePreserving (P : Patch I C) :
    Measure.QuasiMeasurePreserving
      (affine (boundaryNormalizerEquiv (M := M) e C F P) 0).symm
      (volume : Measure CoordinatePlane) volume := by
  exact SteklovLean.BoundaryMatrixGreenTransport.affineNormalizerSymm_quasiMeasurePreserving
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P)

/-- A common support of all seven upper Green slots is carried to its exact
affine image by frozen normalization, before reflection. -/
theorem normalizedUpperGreen_zero_ae_outside_image
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch I C) (G : UpperGreenW22Data f g h) {S : Set CoordinatePlane}
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      f x = 0 ∧ (∀ k, g k x = 0) ∧ ∀ k l, h k l x = 0) :
    let T := affine (boundaryNormalizerEquiv (M := M) e C F P) 0
    ∀ᵐ y ∂volume, y ∉ T '' S →
      normalizedUpperValue (M := M) e C F P f y = 0 ∧
        (∀ i, normalizedUpperFirst (M := M) e C F P g i y = 0) ∧
          ∀ i j, normalizedUpperSecond (M := M) e C F P h i j y = 0 := by
  exact SteklovLean.BoundaryMatrixGreenTransport.normalizedUpperGreen_zero_ae_outside_image
    (frozenBoundaryFluxMatrix e C F P) (frozenBoundaryFluxMatrix_zero_zero_pos e C F P) G hz

end SteklovLean.FullChartBoundaryNormalizedGreenTrace

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.inverseCoeff_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.inverseCoeff_zero_zero

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedValueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedValueTrace_zero

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedFirstTrace_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedFirstTrace_one_zero

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperValue_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperValue_memLp

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperFirst_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperFirst_memLp

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperSecond_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperSecond_memLp

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedValueTrace_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedValueTrace_memLp

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedFirstTrace_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedFirstTrace_memLp

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.boundaryPairing_rescaled_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.boundaryPairing_rescaled_normalizer

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.recombine_pullbackTest_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.recombine_pullbackTest_fderiv

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.haarFactor_mul_boundaryPairing_rescaled_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.haarFactor_mul_boundaryPairing_rescaled_normalizer

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.integral_mul_comp_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.integral_mul_comp_normalizer

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.firstGreen_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.firstGreen_linear

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalized_firstGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalized_firstGreen

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.boundaryPairing_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.boundaryPairing_linear

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.secondGreen_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.secondGreen_linear

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.secondGreen_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.UpperGreenW22Data.secondGreen_bilinear

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalized_secondGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalized_secondGreen

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperGreen_zero_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperGreen_zero_traces

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.transformedSecondValue_symm_normalizedUpperSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.transformedSecondValue_symm_normalizedUpperSecond

/-- info: 'SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperGreen_zero_ae_outside_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedGreenTrace.normalizedUpperGreen_zero_ae_outside_image
