module

public import SteklovLean.RiemannianBoundaryFrozenNormalizer
public import SteklovLean.FullChartCoreDomain
public import SteklovLean.RiemannianC1FluxCoefficients
public import SteklovLean.HalfSpaceOneSidedRellichIntegral
public import SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate
public import SteklovLean.RiemannianBoundaryNormalizedCoefficient

@[expose] public section

/-!
# The one-sided Rellich coefficient of a physical boundary chart

The smooth geometric cutoff is applied before the frozen boundary
normalization.  The resulting matrix is `C¹` on the closed upper half-plane,
is symmetric there, and agrees with the genuine normalized flux matrix on
the open unit-cutoff domain.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Function
open scoped ContDiff Manifold Topology BigOperators Matrix

namespace SteklovLean.RiemannianBoundaryRellichCoefficient

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure ImmersionCoordinates
open RiemannianChartFlux RiemannianC1FluxCoefficients
open RiemannianBoundaryFrozenNormalizer
open HalfSpaceSmoothGreenWitness PlanarFluxOneSided
open HalfSpaceDivergenceExpansion HalfSpaceRellichStress HalfSpaceProductGreen
open HalfSpaceOneSidedRellichIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)

/-- The physical flux matrix localized to its frozen value.  Thus it remains
uniformly nondegenerate outside the patch instead of being cut off to zero. -/
def localizedFluxMatrix (x : CoordinatePlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ coefficient e C P i j x +
    (1 - P.cutoff ((T).symm x)) * frozenBoundaryFluxMatrix e C P i j

/-- The frozen extension of the physical flux matrix is one-sided `C¹` on
the whole closed half-plane. -/
theorem contDiffOn_localizedFluxMatrix (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun x ↦ localizedFluxMatrix e C P x i j)
      upperHalfPlane := by
  have hc := RiemannianC1FluxCoefficients.contDiffOn_coefficient e C P i j
  have hT : ContDiff ℝ ∞ (T).symm := by
    change ContDiff ℝ ∞
      (fun y ↦ (coordinateFrame e).symm
        (y - (-coordinateFrame e P.modelPoint)))
    exact (coordinateFrame e).symm.contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hw : ContDiffOn ℝ 1
      (fun x ↦ 1 - P.cutoff ((T).symm x)) upperHalfPlane := by
    have hp : ContDiff ℝ 1 (fun x ↦ P.cutoff ((T).symm x)) :=
      (P.smooth_cutoff.of_le (by norm_num)).comp
        (hT.of_le (by norm_num))
    exact (contDiff_const.sub hp).contDiffOn
  unfold localizedFluxMatrix
  exact hc.add (hw.mul contDiffOn_const)

/-- Apply the frozen boundary normalization after pulling back by its linear
coordinate change. -/
def normalizedCoefficient (y : CoordinatePlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  ConjugateMetricMatrix.boundaryNormalizedMatrix
    (frozenBoundaryFluxMatrix e C P)
    (localizedFluxMatrix e C P ((boundaryNormalizerEquiv e C P).symm y))

/-- Every normalized entry has exactly the one-sided `C¹` regularity needed
by the Rellich identity. -/
theorem contDiffOn_normalizedCoefficient (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun y ↦ normalizedCoefficient e C P y i j) upperHalfPlane := by
  let A₀ := frozenBoundaryFluxMatrix e C P
  let B := ConjugateMetricMatrix.boundaryNormalizer A₀
  let L := boundaryNormalizerEquiv e C P
  have hL : MapsTo L.symm upperHalfPlane upperHalfPlane := by
    intro y hy
    have himage : L '' upperHalfPlane = upperHalfPlane :=
      boundaryNormalizerEquiv_image_upperHalfPlane e C P
    rw [← himage] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, L.symm_apply_apply]
    exact hx
  have hkl (k l : Fin 2) : ContDiffOn ℝ 1
      (fun y ↦ localizedFluxMatrix e C P (L.symm y) k l) upperHalfPlane := by
    have hc : ContDiffOn ℝ 1
        (fun y ↦ coefficient e C P k l (L.symm y)) upperHalfPlane :=
      (contDiffOn_coefficient e C P k l).comp L.symm.contDiff.contDiffOn hL
    have hT : ContDiff ℝ ∞ (T).symm := by
      change ContDiff ℝ ∞
        (fun y ↦ (coordinateFrame e).symm (y - (-coordinateFrame e P.modelPoint)))
      exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
    have hw : ContDiffOn ℝ 1
        (fun y ↦ 1 - P.cutoff ((T).symm (L.symm y))) upperHalfPlane := by
      exact (contDiff_const.sub
        ((P.smooth_cutoff.of_le (by norm_num)).comp
          (hT.of_le (by norm_num) |>.comp L.symm.contDiff))).contDiffOn
    exact hc.add (hw.mul contDiffOn_const)
  change ContDiffOn ℝ 1 (fun y ↦
    ((A₀ 0 0)⁻¹ • (B * localizedFluxMatrix e C P (L.symm y) * B.transpose)) i j) _
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  fun_prop

private theorem coefficient_offdiag
    (x : CoordinatePlane) (hx : x ∈ upperHalfPlane) :
    coefficient e C P 1 0 x = coefficient e C P 0 1 x := by
  change P.cutoff ((T).symm x) * _ = P.cutoff ((T).symm x) * _
  rw [RiemannianChartFlux.fluxCoeff_symm I (halfSpaceBasis e) (C.centres P.chartIndex) _ 1 0]

/-- The localized physical matrix is symmetric on the closed half-plane. -/
theorem localizedFluxMatrix_symm (x : CoordinatePlane) (hx : x ∈ upperHalfPlane)
    (i j : Fin 2) :
    localizedFluxMatrix e C P x i j = localizedFluxMatrix e C P x j i := by
  have hc : coefficient e C P i j x = coefficient e C P j i x := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (coefficient_offdiag e C P x hx).symm
    · exact coefficient_offdiag e C P x hx
    · rfl
  have hf : frozenBoundaryFluxMatrix e C P i j =
      frozenBoundaryFluxMatrix e C P j i := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (frozenBoundaryFluxMatrix_symm e C P).symm
    · exact frozenBoundaryFluxMatrix_symm e C P
    · rfl
  unfold localizedFluxMatrix
  rw [hc, hf]

/-- Frozen congruence normalization preserves symmetry. -/
theorem normalizedCoefficient_symm (y : CoordinatePlane) (hy : y ∈ upperHalfPlane)
    (i j : Fin 2) :
    normalizedCoefficient e C P y i j = normalizedCoefficient e C P y j i := by
  let A₀ := frozenBoundaryFluxMatrix e C P
  let B := ConjugateMetricMatrix.boundaryNormalizer A₀
  let L := boundaryNormalizerEquiv e C P
  have hx : L.symm y ∈ upperHalfPlane := by
    have himage : L '' upperHalfPlane = upperHalfPlane :=
      boundaryNormalizerEquiv_image_upperHalfPlane e C P
    rw [← himage] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, L.symm_apply_apply]
    exact hx
  have hs := localizedFluxMatrix_symm e C P (L.symm y) hx
  fin_cases i <;> fin_cases j
  · rfl
  · change ((A₀ 0 0)⁻¹ •
        (B * localizedFluxMatrix e C P (L.symm y) * B.transpose)) 0 1 =
      ((A₀ 0 0)⁻¹ •
        (B * localizedFluxMatrix e C P (L.symm y) * B.transpose)) 1 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    rw [hs 1 0]
    ring
  · change ((A₀ 0 0)⁻¹ •
        (B * localizedFluxMatrix e C P (L.symm y) * B.transpose)) 1 0 =
      ((A₀ 0 0)⁻¹ •
        (B * localizedFluxMatrix e C P (L.symm y) * B.transpose)) 0 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    rw [hs 1 0]
    ring
  · rfl

/-- On the unit-cutoff domain, the Rellich coefficient is exactly the
genuine normalized geometric flux matrix at the corresponding chart point. -/
theorem normalizedCoefficient_eq {y : CoordinatePlane}
    (hy : (boundaryNormalizerEquiv e C P).symm y ∈
      FullChartCoreDomain.domain e C P) :
    normalizedCoefficient e C P y =
      normalizedBoundaryFluxMatrix e C P
        ((T).symm ((boundaryNormalizerEquiv e C P).symm y)) := by
  have hmat : localizedFluxMatrix e C P
      ((boundaryNormalizerEquiv e C P).symm y) =
      boundaryFluxMatrixAt e C P
        ((T).symm ((boundaryNormalizerEquiv e C P).symm y)) := by
    apply Matrix.ext
    intro k l
    unfold localizedFluxMatrix
    have hone : P.cutoff ((T).symm ((boundaryNormalizerEquiv e C P).symm y)) = 1 :=
      ((FullChartCoreDomain.mem_domain_iff e C P).mp hy).self_of_nhds
    simp only [coefficient, FullChartSmoothBoundaryScalar.scalar, hone, one_mul,
      sub_self, zero_mul, add_zero, boundaryFluxMatrixAt, RiemannianChartFlux.fluxMatrix]
  unfold normalizedCoefficient normalizedBoundaryFluxMatrix
  rw [hmat]

/-- If the geometric cutoff has its constructed range `[0,1]`, localization
to the frozen matrix preserves the original entrywise oscillation bound. -/
theorem norm_localizedFluxMatrix_sub_frozen_le
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) {err : ℝ}
    (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (i j : Fin 2) :
    ‖localizedFluxMatrix e C P x i j -
      frozenBoundaryFluxMatrix e C P i j‖ ≤ err := by
  let z := (T).symm x
  by_cases hz : z ∈ tsupport P.cutoff
  · have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
      P.modelPoint_mem_frontier hx
    have hzB : z ∈ P.buffer := P.support_range ⟨hz, hr⟩
    have hc := hcut z
    have hraw := hclose z hzB i j
    change ‖P.cutoff z * fluxCoeff I (halfSpaceBasis e) (C.centres P.chartIndex) i j
          ((extChartAt I (C.centres P.chartIndex)).symm z) +
        (1 - P.cutoff z) * frozenBoundaryFluxMatrix e C P i j -
          frozenBoundaryFluxMatrix e C P i j‖ ≤ err
    rw [show P.cutoff z * fluxCoeff I (halfSpaceBasis e) (C.centres P.chartIndex) i j
          ((extChartAt I (C.centres P.chartIndex)).symm z) +
        (1 - P.cutoff z) * frozenBoundaryFluxMatrix e C P i j -
          frozenBoundaryFluxMatrix e C P i j =
        P.cutoff z * (boundaryFluxMatrixAt e C P z i j -
          frozenBoundaryFluxMatrix e C P i j) by
      simp only [boundaryFluxMatrixAt, RiemannianChartFlux.fluxMatrix]
      ring]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    calc
      P.cutoff z * ‖boundaryFluxMatrixAt e C P z i j -
          frozenBoundaryFluxMatrix e C P i j‖ ≤ P.cutoff z * err :=
        mul_le_mul_of_nonneg_left hraw hc.1
      _ ≤ 1 * err := mul_le_mul_of_nonneg_right hc.2 herr
      _ = err := one_mul err
  · have hzero : P.cutoff z = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    change ‖P.cutoff z * _ + (1 - P.cutoff z) *
      frozenBoundaryFluxMatrix e C P i j -
        frozenBoundaryFluxMatrix e C P i j‖ ≤ err
    simp [hzero, herr]

/-- The normalized localized coefficient inherits the standard entrywise
distance-to-identity bound on the whole closed half-plane. -/
theorem norm_normalizedCoefficient_sub_one_apply_le
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) (i j : Fin 2) :
    ‖(normalizedCoefficient e C P y -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j‖ ≤
      ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err := by
  let L := boundaryNormalizerEquiv e C P
  have hx : L.symm y ∈ upperHalfPlane := by
    have himage : L '' upperHalfPlane = upperHalfPlane :=
      boundaryNormalizerEquiv_image_upperHalfPlane e C P
    rw [← himage] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, L.symm_apply_apply]
    exact hx
  exact ConjugateMetricMatrix.norm_boundaryNormalizedMatrix_sub_one_apply_le
    _ _ (frozenBoundaryFluxMatrix_symm e C P)
    (frozenBoundaryFluxMatrix_det e C P)
    (frozenBoundaryFluxMatrix_zero_zero_pos e C P)
    err herr (fun k l ↦ norm_localizedFluxMatrix_sub_frozen_le e C P
      hcut hx herr hclose k l) i j

/-- A half-small normalized oscillation gives the two diagonal inequalities
used by the coercive boundary form. -/
theorem normalizedCoefficient_diagonal_bounds
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err ≤ 1 / 2)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    1 / 2 ≤ normalizedCoefficient e C P y 0 0 ∧
      normalizedCoefficient e C P y 1 1 ≤ 3 / 2 := by
  have h00 := norm_normalizedCoefficient_sub_one_apply_le e C P
    hcut herr hclose hy 0 0
  have h11 := norm_normalizedCoefficient_sub_one_apply_le e C P
    hcut herr hclose hy 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply, if_pos, Real.norm_eq_abs] at h00 h11
  constructor
  · have habs : |normalizedCoefficient e C P y 0 0 - 1| ≤ 1 / 2 :=
      h00.trans hsmall
    linarith [abs_le.mp habs |>.1]
  · have habs : |normalizedCoefficient e C P y 1 1 - 1| ≤ 1 / 2 :=
      h11.trans hsmall
    linarith [abs_le.mp habs |>.2]

/-- The absorption smallness already carried by the finite geometric cover
implies the half-smallness used in the diagonal Rellich bounds. -/
theorem normalizedCoefficient_diagonal_bounds_of_absorption
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    1 / 2 ≤ normalizedCoefficient e C P y 0 0 ∧
      normalizedCoefficient e C P y 1 1 ≤ 3 / 2 := by
  have herror : 0 ≤ ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err :=
    mul_nonneg
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _) herr
  have hhalf : ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err ≤ 1 / 2 := by
    calc
      _ ≤ WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (frozenBoundaryFluxMatrix e C P) * err) := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          WholePlaneWeakW22NormalizedIdentityEstimate.one_le_identityAbsorptionConstant
          herror)
      _ ≤ 1 / 2 := hsmall
  exact normalizedCoefficient_diagonal_bounds e C P
    hcut herr hclose hhalf hy

/-- The same coefficient in the product plane used by the integrated
Rellich identity. -/
def productCoefficient (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  normalizedCoefficient e C P (cle.symm z)

/-- Direct discharge of the one-sided regularity premise of the product-plane
Rellich theorem. -/
theorem contDiffOn_productCoefficient (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun z ↦ productCoefficient e C P z i j) positive := by
  have hmap : MapsTo cle.symm positive upperHalfPlane := by
    intro z hz
    change 0 ≤ (cle.symm z) 0
    simpa only [cle_symm_apply_zero] using (show 0 ≤ z.1 by simpa [positive] using hz)
  exact (contDiffOn_normalizedCoefficient e C P i j).comp
    cle.symm.contDiff.contDiffOn hmap

/-- Direct discharge of the symmetry premise of the product-plane Rellich
theorem. -/
theorem productCoefficient_symm (z : ℝ × ℝ) (hz : z ∈ positive) (i j : Fin 2) :
    productCoefficient e C P z i j = productCoefficient e C P z j i := by
  apply normalizedCoefficient_symm e C P (cle.symm z)
  change 0 ≤ (cle.symm z) 0
  simpa only [cle_symm_apply_zero] using (show 0 ≤ z.1 by simpa [positive] using hz)

/-- On the normalized image of the open unit-cutoff domain, the new `C¹`
Rellich coefficient is exactly the upper coefficient used by the established
normalized Poisson/Hessian construction. -/
theorem productCoefficient_eq_supportedUpperCoefficient
    {z : ℝ × ℝ}
    (hdom : (boundaryNormalizerEquiv e C P).symm (cle.symm z) ∈
      FullChartCoreDomain.domain e C P)
    (hz : z ∈ productUpperHalfPlane) (i j : Fin 2) :
    productCoefficient e C P z i j =
      RiemannianBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C P i j (cle.symm z) := by
  let L := boundaryNormalizerEquiv e C P
  let T₀ := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hyU : L.symm (cle.symm z) ∈ upperHalfPlane := by
    change 0 ≤ (L.symm (cle.symm z)) 0
    have heq : (L.symm (cle.symm z)) 0 = (cle.symm z) 0 := by
      calc
        _ = L (L.symm (cle.symm z)) 0 :=
          (boundaryNormalizerEquiv_apply_zero e C P _).symm
        _ = (cle.symm z) 0 := congrFun (L.apply_symm_apply (cle.symm z)) 0
    rw [heq, cle_symm_apply_zero]
    exact hz.1
  have hbuf : T₀.symm (L.symm (cle.symm z)) ∈ P.buffer :=
    FullChartCoreDomain.inverse_mem_buffer e C P hdom hyU
  have hnorm : cle.symm z ∈
      RiemannianBoundaryNormalizedCoefficient.normalizedBuffer e C P := by
    refine ⟨L.symm (cle.symm z), ?_, ?_⟩
    · refine ⟨T₀.symm (L.symm (cle.symm z)), hbuf, ?_⟩
      exact T₀.apply_symm_apply _
    · change affine L 0 (L.symm (cle.symm z)) = cle.symm z
      rw [affine_apply, add_zero, L.apply_symm_apply]
  rw [show productCoefficient e C P z i j =
      normalizedBoundaryFluxMatrix e C P
        (T₀.symm (L.symm (cle.symm z))) i j by
    exact congrFun (congrFun (normalizedCoefficient_eq e C P hdom) i) j]
  unfold RiemannianBoundaryNormalizedCoefficient.supportedUpperCoefficient
  rw [if_pos hnorm]
  rfl

/-- The exact integrated Rellich identity specialized to the actual
localized and boundary-normalized geometric coefficient. -/
theorem integral_boundary_energy_eq_coefficient_error
    {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux (productCoefficient e C P) f i) i z = 0) :
    ∫ t : ℝ, (productCoefficient e C P (0, t) 0 0 *
          rderiv f 0 (0, t) ^ 2 -
        productCoefficient e C P (0, t) 1 1 *
          rderiv f 1 (0, t) ^ 2) =
      ∫ z, (∑ j, ∑ k,
          rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
            rderiv f j z * rderiv f k z)
        ∂(MeasureTheory.volume.restrict productUpperHalfPlane) := by
  exact integral_boundary_energy_eq_coefficient_error_oneSided
    (contDiffOn_productCoefficient e C P)
    (productCoefficient_symm e C P) hf hfc hdiv

/-- The physical normalized coefficient also supports the inhomogeneous
Rellich identity required by partition-localized harmonic fields.  The
right-hand side is left as a named scalar so that the established normalized
Poisson operator can supply it directly. -/
theorem integral_boundary_energy_eq_coefficient_error_source
    {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux (productCoefficient e C P) f i) i z = g z) :
    ∫ t : ℝ, (productCoefficient e C P (0, t) 0 0 *
          rderiv f 0 (0, t) ^ 2 -
        productCoefficient e C P (0, t) 1 1 *
          rderiv f 1 (0, t) ^ 2) =
      -∫ z, (2 * rderiv f 0 z * g z -
        ∑ j, ∑ k,
          rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
            rderiv f j z * rderiv f k z)
        ∂(MeasureTheory.volume.restrict productUpperHalfPlane) := by
  exact integral_boundary_energy_eq_coefficient_error_source_oneSided
    (contDiffOn_productCoefficient e C P)
    (productCoefficient_symm e C P) hf hfc hdiv

/-- The retained source has the exact principal-plus-drift form.  The first
summand is the normalized Hessian contraction already represented by
`FullChartBoundaryPrincipalRhsOperator`; the second contains only the first
jet and coefficient derivatives and is therefore the lower-order reading
that remains to be attached to that operator. -/
theorem divergence_productCoefficient_eq_principal_add_drift
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {z : ℝ × ℝ} (hz : z ∈ productOpenUpperHalfPlane) :
    (∑ i, rderiv (flux (productCoefficient e C P) f i) i z) =
      (∑ i, ∑ j, productCoefficient e C P z i j *
        fderiv ℝ (fderiv ℝ f) z (Module.Basis.finTwoProd ℝ i)
          (Module.Basis.finTwoProd ℝ j)) +
      (∑ j, drift (productCoefficient e C P) Set.univ j z *
        rderiv f j z) := by
  apply HalfSpaceDivergenceExpansion.divergence_eq isOpen_univ hf.contDiffOn
  · intro i j
    exact (contDiffOn_productCoefficient e C P i j).mono Set.inter_subset_left
  · exact Set.mem_univ z
  · exact hz.1

/-- Each coefficient of the product-plane divergence drift is continuous
up to the physical boundary. -/
theorem productDrift_continuousOn (j : Fin 2) :
    ContinuousOn
      (drift (productCoefficient e C P) Set.univ j) positive := by
  unfold drift
  simpa only [Set.inter_univ] using
    (BoundaryPrincipalLimit.coefficient_drift_continuous isOpen_univ
      (productCoefficient e C P)
      (fun i k ↦ (contDiffOn_productCoefficient e C P i k).mono
        Set.inter_subset_left) j)

/-- On every compact part of the physical half plane, the two drift
coefficients share one finite nonnegative bound. -/
theorem exists_productDrift_bound_on_compact
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKpos : K ⊆ positive) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ∀ j : Fin 2,
      |drift (productCoefficient e C P) Set.univ j z| ≤ D := by
  let d : (ℝ × ℝ) → ℝ := fun z ↦
    ∑ j : Fin 2, |drift (productCoefficient e C P) Set.univ j z|
  have hd : ContinuousOn d K := by
    apply continuousOn_finsetSum
    intro j _
    exact ((productDrift_continuousOn e C P j).mono hKpos).abs
  obtain ⟨M, hM⟩ := hK.bddAbove_image hd
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro z hz j
  have hj : |drift (productCoefficient e C P) Set.univ j z| ≤ d z := by
    exact Finset.single_le_sum
      (fun k _ ↦ abs_nonneg
        (drift (productCoefficient e C P) Set.univ k z))
      (Finset.mem_univ j)
  exact hj.trans ((hM ⟨z, hz, rfl⟩).trans (le_max_right _ _))

end SteklovLean.RiemannianBoundaryRellichCoefficient

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.contDiffOn_localizedFluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.contDiffOn_localizedFluxMatrix

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.contDiffOn_normalizedCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.contDiffOn_normalizedCoefficient

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_symm

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_eq

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.norm_normalizedCoefficient_sub_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.norm_normalizedCoefficient_sub_one_apply_le

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_diagonal_bounds_of_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.normalizedCoefficient_diagonal_bounds_of_absorption

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.productCoefficient_eq_supportedUpperCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.productCoefficient_eq_supportedUpperCoefficient

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.integral_boundary_energy_eq_coefficient_error_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.integral_boundary_energy_eq_coefficient_error_source

/-- info: 'SteklovLean.RiemannianBoundaryRellichCoefficient.exists_productDrift_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRellichCoefficient.exists_productDrift_bound_on_compact
