module

public import SteklovLean.RiemannianBoundaryRellichCoefficient
public import SteklovLean.HalfSpaceTangentialRellich

@[expose] public section

/-! # Uniform intrinsic Rellich constants
The coefficient derivative bound is chosen before every scalar and source.
The smooth estimate uses the true divergence source and the same normalized
metric coefficient. Weak Green approximation remains a separate step.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function MeasureTheory Filter
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRellichUniformSmooth
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceProductGreen HalfSpaceRellichStress HalfSpaceDivergenceExpansion
open HalfSpaceSmoothGreenWitness
open HalfSpaceOneSidedRellichIntegral HalfSpaceTangentialRellich PlanarFluxOneSided
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryNormalizedCoefficient
open RiemannianBoundaryRellichCoefficient RiemannianC1FluxCoefficients
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

theorem normalizedCoefficient_eq_one_of_not_mem_normalizedBuffer
    (P : Patch I C) {y : CoordinatePlane} (hy : y ∈ upperHalfPlane)
    (hnot : y ∉ normalizedBuffer e C P) :
    RiemannianBoundaryRellichCoefficient.normalizedCoefficient e C P y =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L := boundaryNormalizerEquiv e C P
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  have hxU : L.symm y ∈ upperHalfPlane := by
    have himage := boundaryNormalizerEquiv_image_upperHalfPlane e C P
    rw [← himage] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, L.symm_apply_apply]
    exact hx
  have hrange : T.symm (L.symm y) ∈ range I :=
    FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
      P.modelPoint_mem_frontier hxU
  have hnotBuffer : T.symm (L.symm y) ∉ P.buffer := by
    intro hbuf
    apply hnot
    refine ⟨L.symm y, ?_, ?_⟩
    · refine ⟨T.symm (L.symm y), hbuf, T.apply_symm_apply _⟩
    · change affine L 0 (L.symm y) = y
      simp [affine_apply]
  have hnotSupport : T.symm (L.symm y) ∉ tsupport P.cutoff := by
    intro hs
    exact hnotBuffer (P.support_range ⟨hs, hrange⟩)
  have hcut : P.cutoff (T.symm (L.symm y)) = 0 := by
    exact (notMem_tsupport_iff_eventuallyEq.mp hnotSupport).self_of_nhds
  have hloc : localizedFluxMatrix e C P (L.symm y) =
      frozenBoundaryFluxMatrix e C P := by
    apply Matrix.ext
    intro i j
    simp [localizedFluxMatrix, RiemannianC1FluxCoefficients.coefficient,
      FullChartSmoothBoundaryScalar.scalar, T, hcut]
  unfold RiemannianBoundaryRellichCoefficient.normalizedCoefficient
  rw [show boundaryNormalizerEquiv e C P = L by rfl, hloc]
  exact boundaryNormalizer_normalized e C P

/-- The normal derivatives of the physical Rellich coefficient admit one
global bound independent of the scalar to which the estimate is applied.
They vanish off the fixed compact normalized coefficient buffer. -/
theorem exists_uniform_productCoefficient_normalDerivative_bound
    (P : Patch I C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      ∀ j k : Fin 2,
        |rderiv (fun y ↦ productCoefficient e C P y j k) 0 z| ≤ D := by
  classical
  let A := productCoefficient e C P
  obtain ⟨B, hB, _hBsymm, hBA⟩ :=
    HalfSpaceC1SymmetricMatrixExtension.exists_extension
      (contDiffOn_productCoefficient e C P)
      (productCoefficient_symm e C P)
  let K : Set (ℝ × ℝ) := cle '' normalizedBuffer e C P
  have hK : IsCompact K :=
    (normalizedBuffer_compact e C P).image cle.continuous
  let q : (ℝ × ℝ) → ℝ := fun z ↦ ∑ j, ∑ k,
    |rderiv (fun y ↦ B y j k) 0 z|
  have hq : Continuous q := by
    dsimp only [q]
    apply continuous_finsetSum
    intro j hj
    apply continuous_finsetSum
    intro k hk
    exact (continuous_rderiv (hB j k) 0).abs
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  let D := max D₀ 0
  refine ⟨D, le_max_right D₀ 0, ?_⟩
  filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
  intro j k
  have hopen : productOpenUpperHalfPlane ∈ 𝓝 z :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds hz
  have heqBA : (fun y ↦ B y j k) =ᶠ[𝓝 z] (fun y ↦ A y j k) := by
    filter_upwards [hopen] with y hy
    exact congrFun (congrFun (hBA y (show y ∈ positive by
      change 0 ≤ y.1
      exact hy.1.le)) j) k
  have hrBA : rderiv (fun y ↦ B y j k) 0 z =
      rderiv (fun y ↦ A y j k) 0 z := by
    unfold rderiv
    rw [heqBA.fderiv_eq]
  by_cases hzK : z ∈ K
  · have hterm : |rderiv (fun y ↦ B y j k) 0 z| ≤ q z := by
      calc
        _ ≤ ∑ k', |rderiv (fun y ↦ B y j k') 0 z| :=
          Finset.single_le_sum (fun k' _ ↦ abs_nonneg _) (Finset.mem_univ k)
        _ ≤ q z := by
          fin_cases j <;> simp [q, Fin.sum_univ_two] <;> positivity
    have hqD : q z ≤ D₀ := by
      calc
        q z ≤ |q z| := le_abs_self _
        _ = ‖q z‖ := rfl
        _ ≤ D₀ := hD₀ z hzK
    rw [← hrBA]
    exact hterm.trans (hqD.trans (le_max_left D₀ 0))
  · have hKopen : Kᶜ ∈ 𝓝 z := hK.isClosed.isOpen_compl.mem_nhds hzK
    let c : (ℝ × ℝ) → ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) j k
    have heqAc : (fun y ↦ A y j k) =ᶠ[𝓝 z] c := by
      filter_upwards [hopen, hKopen] with y hy hynot
      have hyU : cle.symm y ∈ upperHalfPlane := by
        change 0 ≤ (cle.symm y) 0
        simpa only [cle_symm_apply_zero] using hy.1.le
      have hynot' : cle.symm y ∉ normalizedBuffer e C P := by
        intro hmem
        exact hynot ⟨cle.symm y, hmem, cle.apply_symm_apply y⟩
      have hone := normalizedCoefficient_eq_one_of_not_mem_normalizedBuffer
        e C P hyU hynot'
      exact congrFun (congrFun hone j) k
    have heqBc : (fun y ↦ B y j k) =ᶠ[𝓝 z] c := heqBA.trans heqAc
    rw [← hrBA]
    unfold rderiv
    rw [heqBc.fderiv_eq]
    simp only [rderiv, c, fderiv_const_apply, zero_apply, abs_zero]
    exact le_max_right D₀ 0

/-- One coefficient-error constant controls every smooth scalar; the
constant depends only on the fixed physical coefficient. -/
theorem exists_uniform_integrable_productCoefficient_error_bound
    (P : Patch I C) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : (ℝ × ℝ) → ℝ},
      ContDiff ℝ 2 f →
      Integrable (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
        (volume.restrict productUpperHalfPlane) →
      Integrable (fun z ↦ ∑ j, ∑ k,
        rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
          rderiv f j z * rderiv f k z)
        (volume.restrict productUpperHalfPlane) ∧
      ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
        |∑ j, ∑ k,
            rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
              rderiv f j z * rderiv f k z| ≤
          C₁ * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) := by
  obtain ⟨D, hD, hderiv⟩ :=
    exists_uniform_productCoefficient_normalDerivative_bound e C P
  let C₁ := 2 * D
  refine ⟨C₁, mul_nonneg (by norm_num) hD, ?_⟩
  intro f hf hBulk
  have hbound : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      |∑ j, ∑ k,
          rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
            rderiv f j z * rderiv f k z| ≤
        C₁ * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) := by
    filter_upwards [hderiv] with z hz
    exact abs_coefficientError_le_of_abs_rderiv_le hD (hz)
  refine ⟨(hBulk.const_mul C₁).mono'
    (coefficientError_aestronglyMeasurable
      (contDiffOn_productCoefficient e C P)
      (productCoefficient_symm e C P) hf) ?_, hbound⟩
  filter_upwards [hbound] with z hz
  simpa only [Real.norm_eq_abs] using hz

private theorem reverse_diagonal_bounds
    (P : Patch I C) (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    normalizedCoefficient e C P y 0 0 ≤ 3 / 2 ∧
      1 / 2 ≤ normalizedCoefficient e C P y 1 1 := by
  have herror : 0 ≤ ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err :=
    mul_nonneg (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _) herr
  have hhalf : ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err ≤ 1 / 2 := by
    have H := mul_le_mul_of_nonneg_right
      WholePlaneWeakW22NormalizedIdentityEstimate.one_le_identityAbsorptionConstant herror
    rw [one_mul] at H
    exact H.trans hsmall
  have h00 := norm_normalizedCoefficient_sub_one_apply_le e C P hcut herr hclose hy 0 0
  have h11 := norm_normalizedCoefficient_sub_one_apply_le e C P hcut herr hclose hy 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply, if_pos, Real.norm_eq_abs] at h00 h11
  constructor
  · have h := abs_le.mp (h00.trans hhalf)
    linarith [h.2]
  · have h := abs_le.mp (h11.trans hhalf)
    linarith [h.1]

/-- One constant for the actual physical coefficient controls the tangential
boundary energy of every smooth compact scalar. It is chosen before the
scalar; the original normalized source and its coefficient error are retained. -/
theorem exists_uniform_smooth_estimate
    (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (f g : (ℝ × ℝ) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      MemLp g 2 (volume.restrict productUpperHalfPlane) →
      (∀ z ∈ productOpenUpperHalfPlane,
        ∑ i, rderiv (flux (productCoefficient e C P) f i) i z = g z) →
      (1 / 2 : ℝ) * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) +
          C₁ * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
            ∂(volume.restrict productUpperHalfPlane)) +
          ∫ z, (rderiv f 0 z ^ 2 + g z ^ 2)
            ∂(volume.restrict productUpperHalfPlane) := by
  obtain ⟨C₁, hC₁, huniform⟩ :=
    exists_uniform_integrable_productCoefficient_error_bound e C P
  refine ⟨C₁, hC₁, ?_⟩
  intro f g hf hfc hg hdiv
  let sourceEnergy : (ℝ × ℝ) → ℝ := fun z ↦ rderiv f 0 z ^ 2 + g z ^ 2
  have hmem (i : Fin 2) : MemLp (fun z ↦ rderiv f i z) 2
      (volume.restrict productUpperHalfPlane) := by
    have hd : ContDiff ℝ 1 (fun z ↦ rderiv f i z) := by
      unfold rderiv
      exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hdc : HasCompactSupport (fun z ↦ rderiv f i z) := by
      unfold rderiv
      exact EuclideanClosable.hasCompactSupport_fderiv_apply hfc
        (Module.Basis.finTwoProd ℝ i)
    exact (hd.continuous.memLp_of_hasCompactSupport hdc).restrict
      productUpperHalfPlane
  have hBulk : Integrable
      (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
      (volume.restrict productUpperHalfPlane) :=
    (hmem 0).integrable_sq.add (hmem 1).integrable_sq
  obtain ⟨herrorInt, herror⟩ := huniform hf hBulk
  have hSource : Integrable (fun z ↦ 2 * rderiv f 0 z * g z)
      (volume.restrict productUpperHalfPlane) := by
    have hmul := (hmem 0).integrable_mul hg
    simpa only [Pi.mul_apply, mul_assoc] using hmul.const_mul 2
  have hSourceEnergy : Integrable sourceEnergy
      (volume.restrict productUpperHalfPlane) :=
    (hmem 0).integrable_sq.add hg.integrable_sq
  have hsource : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      2 * rderiv f 0 z * g z ≤ 1 * sourceEnergy z := by
    filter_upwards [] with z
    dsimp only [sourceEnergy]
    rw [one_mul]
    nlinarith [sq_nonneg (rderiv f 0 z - g z)]
  have hnormal : ∀ᵐ t : ℝ,
      productCoefficient e C P (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 ≤
        (3 / 2 : ℝ) * rderiv f 0 (0, t) ^ 2 := by
    filter_upwards [] with t
    have hb := reverse_diagonal_bounds e C P
      hcut herr hclose hsmall
      (y := cle.symm ((0, t) : ℝ × ℝ)) (by
        change 0 ≤ (cle.symm ((0, t) : ℝ × ℝ)) 0
        simp only [cle_symm_apply_zero]
        norm_num)
    exact mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (rderiv f 0 (0, t)))
  have htangential : ∀ᵐ t : ℝ,
      (1 / 2 : ℝ) * rderiv f 1 (0, t) ^ 2 ≤
        productCoefficient e C P (0, t) 1 1 * rderiv f 1 (0, t) ^ 2 := by
    filter_upwards [] with t
    have hb := reverse_diagonal_bounds e C P
      hcut herr hclose hsmall
      (y := cle.symm ((0, t) : ℝ × ℝ)) (by
        change 0 ≤ (cle.symm ((0, t) : ℝ × ℝ)) 0
        simp only [cle_symm_apply_zero]
        norm_num)
    exact mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (rderiv f 1 (0, t)))
  have herror' : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      -(∑ j, ∑ k,
        rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
          rderiv f j z * rderiv f k z) ≤
        C₁ * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) :=
    herror.mono fun z hz ↦ (neg_le_abs _).trans hz
  have H := boundary_tangential_integral_le_source
    (contDiffOn_productCoefficient e C P)
    (productCoefficient_symm e C P) hf hfc hdiv
    (1 / 2) (3 / 2) C₁ 1 sourceEnergy
    (integrable_boundary_rderiv_sq hf hfc 0)
    (integrable_boundary_coefficient_rderiv_sq
      (contDiffOn_productCoefficient e C P) hf hfc 0)
    (integrable_boundary_rderiv_sq hf hfc 1)
    (integrable_boundary_coefficient_rderiv_sq
      (contDiffOn_productCoefficient e C P) hf hfc 1)
    herrorInt hBulk hSource hSourceEnergy hnormal htangential herror' hsource
  simpa only [sourceEnergy, one_mul] using H

/-- The same coefficient control gives the reverse Rellich direction: the
normal boundary derivative is bounded by the tangential derivative, bulk
first energy, and the full divergence source.  For a harmonic local Green
field the last term contains no external source. -/
theorem exists_uniform_smooth_normal_estimate
    (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l -
        frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (f g : (ℝ × ℝ) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      MemLp g 2 (volume.restrict productUpperHalfPlane) →
      (∀ z ∈ productOpenUpperHalfPlane,
        ∑ i, rderiv (flux (productCoefficient e C P) f i) i z = g z) →
      (1 / 2 : ℝ) * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) +
          C₁ * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
            ∂(volume.restrict productUpperHalfPlane)) +
          ∫ z, (rderiv f 0 z ^ 2 + g z ^ 2)
            ∂(volume.restrict productUpperHalfPlane) := by
  obtain ⟨C₁, hC₁, huniform⟩ :=
    exists_uniform_integrable_productCoefficient_error_bound e C P
  refine ⟨C₁, hC₁, ?_⟩
  intro f g hf hfc hg hdiv
  let sourceEnergy : (ℝ × ℝ) → ℝ := fun z ↦ rderiv f 0 z ^ 2 + g z ^ 2
  have hmem (i : Fin 2) : MemLp (fun z ↦ rderiv f i z) 2
      (volume.restrict productUpperHalfPlane) := by
    have hd : ContDiff ℝ 1 (fun z ↦ rderiv f i z) := by
      unfold rderiv
      exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hdc : HasCompactSupport (fun z ↦ rderiv f i z) := by
      unfold rderiv
      exact EuclideanClosable.hasCompactSupport_fderiv_apply hfc
        (Module.Basis.finTwoProd ℝ i)
    exact (hd.continuous.memLp_of_hasCompactSupport hdc).restrict
      productUpperHalfPlane
  have hBulk : Integrable
      (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
      (volume.restrict productUpperHalfPlane) :=
    (hmem 0).integrable_sq.add (hmem 1).integrable_sq
  obtain ⟨herrorInt, herror⟩ := huniform hf hBulk
  have hSource : Integrable (fun z ↦ 2 * rderiv f 0 z * g z)
      (volume.restrict productUpperHalfPlane) := by
    have hmul := (hmem 0).integrable_mul hg
    simpa only [Pi.mul_apply, mul_assoc] using hmul.const_mul 2
  have hSourceEnergy : Integrable sourceEnergy
      (volume.restrict productUpperHalfPlane) :=
    (hmem 0).integrable_sq.add hg.integrable_sq
  have hsource : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      -(2 * rderiv f 0 z * g z) ≤ 1 * sourceEnergy z := by
    filter_upwards [] with z
    dsimp only [sourceEnergy]
    rw [one_mul]
    nlinarith [sq_nonneg (rderiv f 0 z + g z)]
  have hnormal : ∀ᵐ t : ℝ,
      (1 / 2 : ℝ) * rderiv f 0 (0, t) ^ 2 ≤
        productCoefficient e C P (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 := by
    filter_upwards [] with t
    have hb := normalizedCoefficient_diagonal_bounds_of_absorption e C P
      hcut herr hclose hsmall
      (y := cle.symm ((0, t) : ℝ × ℝ)) (by
        change 0 ≤ (cle.symm ((0, t) : ℝ × ℝ)) 0
        simp only [cle_symm_apply_zero]
        norm_num)
    exact mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (rderiv f 0 (0, t)))
  have htangential : ∀ᵐ t : ℝ,
      productCoefficient e C P (0, t) 1 1 * rderiv f 1 (0, t) ^ 2 ≤
        (3 / 2 : ℝ) * rderiv f 1 (0, t) ^ 2 := by
    filter_upwards [] with t
    have hb := normalizedCoefficient_diagonal_bounds_of_absorption e C P
      hcut herr hclose hsmall
      (y := cle.symm ((0, t) : ℝ × ℝ)) (by
        change 0 ≤ (cle.symm ((0, t) : ℝ × ℝ)) 0
        simp only [cle_symm_apply_zero]
        norm_num)
    exact mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (rderiv f 1 (0, t)))
  have herror' : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      (∑ j, ∑ k,
        rderiv (fun y ↦ productCoefficient e C P y j k) 0 z *
          rderiv f j z * rderiv f k z) ≤
        C₁ * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) :=
    herror.mono fun _ hz ↦ (le_abs_self _).trans hz
  have H := boundary_normal_integral_le_source_oneSided
    (contDiffOn_productCoefficient e C P)
    (productCoefficient_symm e C P) hf hfc hdiv
    (1 / 2) (3 / 2) C₁ 1 sourceEnergy
    (integrable_boundary_rderiv_sq hf hfc 0)
    (integrable_boundary_coefficient_rderiv_sq
      (contDiffOn_productCoefficient e C P) hf hfc 0)
    (integrable_boundary_rderiv_sq hf hfc 1)
    (integrable_boundary_coefficient_rderiv_sq
      (contDiffOn_productCoefficient e C P) hf hfc 1)
    herrorInt hBulk hSource hSourceEnergy hnormal htangential herror' hsource
  simpa only [sourceEnergy, one_mul] using H

end SteklovLean.RiemannianRellichUniformSmooth

/-- info: 'SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_productCoefficient_normalDerivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_productCoefficient_normalDerivative_bound

/-- info: 'SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_integrable_productCoefficient_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_integrable_productCoefficient_error_bound

/-- info: 'SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_smooth_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_smooth_estimate

/-- info: 'SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_smooth_normal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichUniformSmooth.exists_uniform_smooth_normal_estimate
