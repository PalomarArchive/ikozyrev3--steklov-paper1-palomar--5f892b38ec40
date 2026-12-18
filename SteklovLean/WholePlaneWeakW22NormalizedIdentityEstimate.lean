module

public import SteklovLean.WholePlaneWeakW22LinearTransport
public import SteklovLean.L2CoefficientFreezing
public import SteklovLean.LocalEllipticAbsorption

@[expose] public section

/-!
# Identity estimate after boundary normalization

The linearly normalized whole-plane carrier is moved to the standard
Euclidean plane.  Its target-coordinate weak Hessian and compact support
then feed the frozen Fourier estimate with the identity matrix.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate

open WeakDeriv AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open WholePlaneWeakW22Elliptic WholePlaneWeakW22LinearTransport

abbrev StandardPlane := EuclideanSpace ℝ (Fin 2)

def standardValue (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) : Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0
    (transportedValue L u)

def standardFirst (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (i : Fin 2) :
    Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0
    (transportedFirst L u i)

def standardSecond (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (i j : Fin 2) :
    Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0
    (transportedSecond L u i j)

/-- The twice-transported slots remain the genuine standard-coordinate
weak ordered second derivatives. -/
theorem standard_weak_second (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume (standardValue L u) (standardFirst L u i)
      (standardSecond L u i j) ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) j) := by
  have H := (transported_weak_second L u i j).toOnLocallyL2
    (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (U := univ)
  have HT := transportL2_weakSecond volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 _ _ _ H
  have HU : HasWeakSecondLineDerivAtOn volume (standardValue L u)
      (standardFirst L u i) (standardSecond L u i j)
      (FullChartBoundaryH2Rellich.planeEquiv (coordinateAxis i))
      (FullChartBoundaryH2Rellich.planeEquiv (coordinateAxis j)) univ := by
    simpa [standardValue, standardFirst, standardSecond] using HT.1
  rw [FullChartBoundaryH2Rellich.planeEquiv_coordinateAxis,
    FullChartBoundaryH2Rellich.planeEquiv_coordinateAxis] at HU
  exact ⟨fun φ hφ hφc ↦ HU.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ HU.2 φ hφ hφc (subset_univ _)⟩

private theorem planeAffineSymm_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving
      (affine FullChartBoundaryH2Rellich.planeEquiv 0).symm
      (volume : Measure StandardPlane) (volume : Measure CoordinatePlane) := by
  have heq : (affine FullChartBoundaryH2Rellich.planeEquiv 0).symm =
      affine FullChartBoundaryH2Rellich.planeEquiv.symm 0 := by
    ext x j
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine FullChartBoundaryH2Rellich.planeEquiv.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume FullChartBoundaryH2Rellich.planeEquiv.symm 0]
  exact Measure.smul_absolutelyContinuous

/-- The standard-plane Hessian slot has the literal two-stage inverse
coordinate formula: first undo the final identification of the planes and
then undo the chosen linear normalization. -/
theorem standardSecond_coe_ae
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    (i j : Fin 2) :
    ((standardSecond L u i j : Lp ℝ 2
        (volume : Measure StandardPlane)) : StandardPlane → ℝ) =ᵐ[volume]
      (fun x ↦ transformedSecondValue L
        (fun k l ↦ u.second k l
          ((affine L 0).symm
            ((affine FullChartBoundaryH2Rellich.planeEquiv 0).symm x))) i j) := by
  have houter := transportL2_coe_ae volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 (transportedSecond L u i j) (.rfl)
  have hinner := QuasiMeasurePreserving.ae planeAffineSymm_quasiMeasurePreserving
    (transportedSecond_coe_ae L u i j)
  filter_upwards [houter, hinner] with x hx hix
  exact hx.trans hix

/-- With the identity as the first transport, a standard Hessian slot is
just the original slot evaluated through the final plane identification. -/
theorem standardSecond_refl_coe_ae (u : WholePlaneWeakW22) (i j : Fin 2) :
    ((standardSecond (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u i j :
        Lp ℝ 2 (volume : Measure StandardPlane)) : StandardPlane → ℝ) =ᵐ[volume]
      (fun x ↦ u.second i j
        ((affine FullChartBoundaryH2Rellich.planeEquiv 0).symm x)) := by
  filter_upwards [standardSecond_coe_ae
    (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u i j] with x hx
  rw [hx]
  fin_cases i <;> fin_cases j <;>
    simp [transformedSecondValue, inverseCoeff, coordinateAxis,
      AffineHaarWeakTransport.affine_symm_apply]

/-- The norm of an original whole-plane Hessian slot is controlled by its
standard-plane identity transport. -/
theorem norm_secondL2_le_standardSecond_refl
    (u : WholePlaneWeakW22) (i j : Fin 2) :
    ‖secondL2 u i j‖ ≤
      ((haarFactor (volume : Measure StandardPlane)
        (volume : Measure CoordinatePlane)
        FullChartBoundaryH2Rellich.planeEquiv.symm)⁻¹).toReal ^ (1 / (2 : ℝ)) *
      ‖standardSecond (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u i j‖ := by
  simpa [standardSecond, transportedSecond_refl_eq] using
    norm_le_transportL2 (volume : Measure CoordinatePlane)
      (volume : Measure StandardPlane)
      FullChartBoundaryH2Rellich.planeEquiv 0 (secondL2 u i j)

/-- A compact common support is preserved by the final identification with
the standard Euclidean plane. -/
theorem standard_zero_ae_outside
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    {K : Set CoordinatePlane}
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      (transportedValue L u : CoordinatePlane → ℝ) y = 0 ∧
        (∀ i, (transportedFirst L u i : CoordinatePlane → ℝ) y = 0) ∧
          ∀ i j, (transportedSecond L u i j : CoordinatePlane → ℝ) y = 0) :
    let T := affine FullChartBoundaryH2Rellich.planeEquiv 0
    ∀ᵐ y ∂volume, y ∉ T '' K →
      standardValue L u y = 0 ∧ (∀ i, standardFirst L u i y = 0) ∧
        ∀ i j, standardSecond L u i j y = 0 := by
  let T := affine FullChartBoundaryH2Rellich.planeEquiv 0
  have hp := QuasiMeasurePreserving.ae planeAffineSymm_quasiMeasurePreserving hz
  have hv := transportL2_coe_ae volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 (transportedValue L u) (.rfl)
  have hg := ae_all_iff.mpr fun i ↦ transportL2_coe_ae volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 (transportedFirst L u i) (.rfl)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    transportL2_coe_ae volume volume FullChartBoundaryH2Rellich.planeEquiv 0
      (transportedSecond L u i j) (.rfl)
  filter_upwards [hp, hv, hg, hh] with y hy hvy hgy hhy hnot
  have hnot' : T.symm y ∉ K := by
    intro hm
    exact hnot ⟨T.symm y, hm, T.apply_symm_apply y⟩
  have hzero := hy hnot'
  exact ⟨hvy.trans hzero.1, fun i ↦ (hgy i).trans (hzero.2.1 i),
    fun i j ↦ (hhy i j).trans (hzero.2.2 i j)⟩

theorem identity_quadraticSymbol (ξ : StandardPlane) :
    FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ = ‖ξ‖ ^ 2 := by
  rw [FrozenEllipticDistributionH2.quadraticSymbol,
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left ξ,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Matrix.one_apply]
  ring

/-- Explicit constant-coefficient Fourier estimate for the normalized
carrier.  The principal frozen reading is now the identity-matrix reading. -/
theorem sum_norm_standardSecond_le_identity
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      (transportedValue L u : CoordinatePlane → ℝ) y = 0 ∧
        (∀ i, (transportedFirst L u i : CoordinatePlane → ℝ) y = 0) ∧
          ∀ i j, (transportedSecond L u i j : CoordinatePlane → ℝ) y = 0) :
    (∑ ij : Fin 2 × Fin 2, ‖standardSecond L u ij.1 ij.2‖) ≤
      4 * (2 * Real.pi) ^ 2 *
        (‖standardValue L u‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
          ‖FrozenEllipticDistributionH2.frozenReading
            (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (fun i j ↦ RealLaplacianH2.complexifyL2 (standardSecond L u i j))‖) := by
  let T := affine FullChartBoundaryH2Rellich.planeEquiv 0
  have hTK : IsCompact (T '' K) := hK.image T.continuous
  have hzT := standard_zero_ae_outside L u hz
  have hq0 (ξ : StandardPlane) : 0 ≤
      FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ := by
    rw [identity_quadraticSymbol]
    positivity
  have hell (ξ : StandardPlane) : ‖ξ‖ ^ 2 ≤
      (1 : ℝ) * FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ := by
    rw [identity_quadraticSymbol, one_mul]
  have H := FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix
    (EuclideanSpace.basisFun (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    hTK (standardValue L u) (standardFirst L u) (standardSecond L u) hzT
    (standard_weak_second L u) hq0 1 le_rfl hell
    (FrozenEllipticDistributionH2.inverseBesselSymbol_hasTemperateGrowth
      (EuclideanSpace.basisFun (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) hq0)
  simpa only [mul_one, mul_assoc] using H

/-- The fixed numerical constant used to absorb a variable coefficient
error into the identity-matrix Fourier estimate. -/
def identityAbsorptionConstant : ℝ :=
  4 * (2 * Real.pi) ^ 2 *
    max 1 ‖ExplicitLaplacianH2.laplacianCoefficient‖

theorem identityAbsorptionConstant_nonneg : 0 ≤ identityAbsorptionConstant := by
  unfold identityAbsorptionConstant
  positivity

/-- The absorption constant dominates one, so its half-smallness hypothesis
also implies the raw normalized coefficient error is at most one half. -/
theorem one_le_identityAbsorptionConstant : 1 ≤ identityAbsorptionConstant := by
  have hbase : 1 ≤ 4 * (2 * Real.pi) ^ 2 := by
    nlinarith [Real.two_le_pi]
  have hmax : 1 ≤ max 1 ‖ExplicitLaplacianH2.laplacianCoefficient‖ :=
    le_max_left _ _
  unfold identityAbsorptionConstant
  calc
    1 ≤ 4 * (2 * Real.pi) ^ 2 := hbase
    _ = (4 * (2 * Real.pi) ^ 2) * 1 := by ring
    _ ≤ (4 * (2 * Real.pi) ^ 2) *
        max 1 ‖ExplicitLaplacianH2.laplacianCoefficient‖ := by
      exact mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Once a variable principal reading is within `ε` times the full Hessian
sum of the identity reading, the half-smallness condition absorbs the error
and bounds the Hessian by value plus the variable reading. -/
theorem sum_norm_standardSecond_le_variableReading
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      (transportedValue L u : CoordinatePlane → ℝ) y = 0 ∧
        (∀ i, (transportedFirst L u i : CoordinatePlane → ℝ) y = 0) ∧
          ∀ i j, (transportedSecond L u i j : CoordinatePlane → ℝ) y = 0)
    (R : Lp ℝ 2 (volume : Measure StandardPlane)) (ε : ℝ)
    (herr : ‖R - L2CoefficientFreezing.frozenRealReading
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (standardSecond L u)‖ ≤
      ε * ∑ ij : Fin 2 × Fin 2, ‖standardSecond L u ij.1 ij.2‖)
    (hsmall : identityAbsorptionConstant * ε ≤ 1 / 2) :
    (∑ ij : Fin 2 × Fin 2, ‖standardSecond L u ij.1 ij.2‖) ≤
      2 * identityAbsorptionConstant * (‖standardValue L u‖ + ‖R‖) := by
  let H := ∑ ij : Fin 2 × Fin 2, ‖standardSecond L u ij.1 ij.2‖
  let frozen := L2CoefficientFreezing.frozenRealReading
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (standardSecond L u)
  let d := ‖ExplicitLaplacianH2.laplacianCoefficient‖
  let D := max 1 d
  let C := identityAbsorptionConstant
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hdD : d ≤ D := le_max_right _ _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hC0 : 0 ≤ C := identityAbsorptionConstant_nonneg
  have hfrozen : ‖frozen‖ ≤ ‖R‖ + ‖R - frozen‖ := by
    calc
      ‖frozen‖ = ‖R - (R - frozen)‖ := by congr 1; abel
      _ ≤ ‖R‖ + ‖R - frozen‖ := norm_sub_le _ _
  have hfourier := sum_norm_standardSecond_le_identity L u hK hz
  have hfourierReal := hfourier
  rw [← L2CoefficientFreezing.complexify_frozenRealReading,
    RealLaplacianH2.norm_complexifyL2] at hfourierReal
  have hfourier' : H ≤ C * (‖standardValue L u‖ + ‖R‖ + ‖R - frozen‖) := by
    have hinside :
        ‖standardValue L u‖ + d * ‖frozen‖ ≤
          D * (‖standardValue L u‖ + ‖R‖ + ‖R - frozen‖) := by
      have hv0 : 0 ≤ ‖standardValue L u‖ := norm_nonneg _
      have hR0 : 0 ≤ ‖R‖ := norm_nonneg _
      have he0 : 0 ≤ ‖R - frozen‖ := norm_nonneg _
      calc
        _ ≤ ‖standardValue L u‖ + d * (‖R‖ + ‖R - frozen‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrozen hd0)
        _ ≤ D * (‖standardValue L u‖ + ‖R‖ + ‖R - frozen‖) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hdD) (add_nonneg hR0 he0),
            mul_nonneg (sub_nonneg.mpr hD1) hv0]
    calc
      H ≤ 4 * (2 * Real.pi) ^ 2 *
          (‖standardValue L u‖ + d * ‖frozen‖) := by
        simpa only [H, frozen, d] using hfourierReal
      _ ≤ 4 * (2 * Real.pi) ^ 2 *
          (D * (‖standardValue L u‖ + ‖R‖ + ‖R - frozen‖)) :=
        mul_le_mul_of_nonneg_left hinside (by positivity)
      _ = C * (‖standardValue L u‖ + ‖R‖ + ‖R - frozen‖) := by
        simp [C, identityAbsorptionConstant, D]
        ring
  have herr' : ‖R - frozen‖ ≤ ε * H := by simpa [frozen, H] using herr
  have hestimate : H ≤ C * (‖standardValue L u‖ + ‖R‖ + ε * H) :=
    hfourier'.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl herr') hC0)
  exact LocalEllipticAbsorption.absorb_of_mul_le_half hH hsmall hestimate

end SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate

section AxiomCheck

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.one_le_identityAbsorptionConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.one_le_identityAbsorptionConstant

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_identity

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_variableReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_variableReading

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond_coe_ae

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond_refl_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond_refl_coe_ae

/-- info: 'SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.norm_secondL2_le_standardSecond_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate.norm_secondL2_le_standardSecond_refl

end AxiomCheck
