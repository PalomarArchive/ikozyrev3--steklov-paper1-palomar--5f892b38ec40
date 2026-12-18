module

public import SteklovLean.FullChartBoundaryLocalizedOddExtension
public import SteklovLean.FullChartBoundaryFrozenNormalizer
public import SteklovLean.FullChartBoundaryNormalizedGreenTrace
public import SteklovLean.WholePlaneWeakW22LinearTransport
public import SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate
public import SteklovLean.FullChartBoundaryNormalizedCoefficient
public import SteklovLean.BoundaryNormalizedPrincipalTransport

@[expose] public section

/-!
# Boundary-normalized localized odd extensions

The genuine partition-localized zero-trace carrier is transported through
the triangular normalizer frozen at its physical boundary point.  The result
has the actual target-coordinate weak Hessian and a constructed compact
support.  Since the normalizer preserves the half-plane, this is the
Fourier-ready normalized boundary carrier rather than an unrelated whole-
plane model.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Matrix
open scoped ContDiff Manifold Topology ENNReal Matrix BigOperators

namespace SteklovLean.FullChartBoundaryNormalizedOddExtension

open ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryLocalizationSystem FullChartBoundaryJetSystem
open FullChartCompactBoundaryCompatibility FullChartBoundaryTraceOperator
open FullChartGlobalZeroTraceLocal
open FullChartGlobalBoundaryMeasure HalfSpaceW22Extension HalfSpaceW22SeamClosure
open FullChartBoundaryLocalizedOddExtension FullChartBoundaryFrozenNormalizer
open FullChartBoundaryNormalizedGreenTrace
open WholePlaneWeakW22LinearTransport AffineHaarWeakTransport
open BoundaryNormalizedPrincipalTransport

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
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "X" => Domain e μ C F rho δ hE

/-- On the normalized image of the physical buffer, contraction of the
normalized geometric coefficient with the normalized one-sided Hessian is
exactly the original physical contraction, up to the scalar built into the
boundary normalizer.  This is the pointwise bridge needed before odd
reflection; in particular the coefficient and Hessian are evaluated at the
same original point. -/
theorem supportedUpperCoefficient_contract_normalizedUpperSecond {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (i : Fin r) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (z : E) (hz : z ∈ (P i).buffer) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let L := boundaryNormalizerEquiv e C F (P i)
    let y := affine L 0 (T z)
    (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C F (P i) kl.1 kl.2 y *
      normalizedUpperSecond e C F (P i) h kl.1 kl.2 y) =
      ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
        ∑ kl : Fin 2 × Fin 2,
          boundaryFluxMatrixAt e C F (P i) z kl.1 kl.2 *
            h kl.1 kl.2 (T z) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let L := boundaryNormalizerEquiv e C F (P i)
  let y := affine L 0 (T z)
  dsimp only
  change (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C F (P i) kl.1 kl.2 y *
      normalizedUpperSecond e C F (P i) h kl.1 kl.2 y) =
      ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
        ∑ kl : Fin 2 × Fin 2,
          boundaryFluxMatrixAt e C F (P i) z kl.1 kl.2 * h kl.1 kl.2 (T z)
  have hy : y ∈ FullChartBoundaryNormalizedCoefficient.normalizedBuffer
      e C F (P i) := by
    exact ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
  have hpre :
      (FullChartBoundaryNormalizedCoefficient.centeredChart e C (P i)).symm
          ((boundaryNormalizerEquiv e C F (P i)).symm y) = z := by
    change T.symm (L.symm (affine L 0 (T z))) = z
    rw [affine_apply, add_zero, L.symm_apply_apply, T.symm_apply_apply]
  simp_rw [FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient,
    if_pos hy, hpre]
  change (∑ kl : Fin 2 × Fin 2,
      normalizedBoundaryFluxMatrix e C F (P i) z kl.1 kl.2 *
        transformedSecondValue L
          (fun k l ↦ h k l ((affine L 0).symm y)) kl.1 kl.2) = _
  have hyPre : (affine L 0).symm y = T z := by
    change (affine L 0).symm (affine L 0 (T z)) = T z
    exact (affine L 0).symm_apply_apply (T z)
  rw [hyPre]
  exact boundaryNormalized_contract_transformed
    (frozenBoundaryFluxMatrix e C F (P i))
    (boundaryFluxMatrixAt e C F (P i) z)
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F (P i)).ne'
    (fun k l ↦ h k l (T z))

/-- Coordinate form of the same bridge at an arbitrary normalized point of
the buffer.  Both occurrences of the inverse normalizer are now explicit,
which is the form used to identify the localized PDE right-hand side. -/
theorem supportedUpperCoefficient_contract_normalizedUpperSecond_of_mem
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (y : CoordinatePlane)
    (hy : y ∈ FullChartBoundaryNormalizedCoefficient.normalizedBuffer e C F P) :
    (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C F P kl.1 kl.2 y *
      normalizedUpperSecond e C F P h kl.1 kl.2 y) =
      ((frozenBoundaryFluxMatrix e C F P) 0 0)⁻¹ *
        ∑ kl : Fin 2 × Fin 2,
          boundaryFluxMatrixAt e C F P
              ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm
                ((boundaryNormalizerEquiv e C F P).symm y)) kl.1 kl.2 *
            h kl.1 kl.2 ((boundaryNormalizerEquiv e C F P).symm y) := by
  simp_rw [FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient,
    if_pos hy]
  change (∑ kl : Fin 2 × Fin 2,
      normalizedBoundaryFluxMatrix e C F P
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm
            ((boundaryNormalizerEquiv e C F P).symm y)) kl.1 kl.2 *
        transformedSecondValue (boundaryNormalizerEquiv e C F P)
          (fun k l ↦ h k l ((affine (boundaryNormalizerEquiv e C F P) 0).symm y))
            kl.1 kl.2) = _
  rw [show (affine (boundaryNormalizerEquiv e C F P) 0).symm y =
      (boundaryNormalizerEquiv e C F P).symm y by
    simp [AffineHaarWeakTransport.affine_symm_apply]]
  exact boundaryNormalized_contract_transformed
    (frozenBoundaryFluxMatrix e C F P)
    (boundaryFluxMatrixAt e C F P
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm
        ((boundaryNormalizerEquiv e C F P).symm y)))
    (frozenBoundaryFluxMatrix_zero_zero_pos e C F P).ne'
    (fun k l ↦ h k l ((boundaryNormalizerEquiv e C F P).symm y))

/-- Reflection preserves the normalized principal expression exactly: the
complementary coefficient parity cancels the Hessian parity and produces
the odd extension of the upper-half-plane contraction. -/
theorem wholePlaneCoefficient_contract_oddExtendSecond
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (y : CoordinatePlane) :
    (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.wholePlaneCoefficient
        e C F P kl.1 kl.2 y *
      HalfSpaceDirichletOddExtension.oddExtendSecond h kl.1 kl.2 y) =
      HalfSpaceDirichletOddExtension.oddExtendValue
        (fun q ↦ ∑ kl : Fin 2 × Fin 2,
          FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
            e C F P kl.1 kl.2 q * h kl.1 kl.2 q) y := by
  exact HalfSpaceOddCoefficientExtension.sum_reflectedCoefficient_mul_oddExtendSecond
    (FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient e C F P) h y

/-- On the normalized buffer, the upper principal reading of the actual
twice-localized packet is the frozen scalar times the original coordinate
principal reading, multiplied by the boundary partition weight, plus the
explicit commutator of that second localization. -/
theorem supportedUpperCoefficient_contract_normalizedLocalizedSecond_of_mem {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) (q : CoordinatePlane)
    (hq : q ∈ FullChartBoundaryNormalizedCoefficient.normalizedBuffer
      e C F (P i)) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let L := boundaryNormalizerEquiv e C F (P i)
    let s := L.symm q
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    let f := FullChartBoundaryDensity.coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
    let a := HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)
    let A := fun k l y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l
    (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C F (P i) kl.1 kl.2 q *
      normalizedUpperSecond e C F (P i)
        (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i)
          kl.1 kl.2 q) =
      ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
        (a s * (∑ kl : Fin 2 × Fin 2,
          A kl.1 kl.2 s * v.2.2 kl.1 kl.2 s) +
          HalfSpaceGreenMultiplier.principalCommutator A a f
            (fun k ↦ v.2.1 k) s) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let L := boundaryNormalizerEquiv e C F (P i)
  let s := L.symm q
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := FullChartBoundaryDensity.coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let a := HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)
  let A := fun k l y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l
  rw [supportedUpperCoefficient_contract_normalizedUpperSecond_of_mem
    e C F (P i)
      (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i) q hq]
  change ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
      (∑ kl : Fin 2 × Fin 2,
        A kl.1 kl.2 s *
          localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i
            kl.1 kl.2 s) = _
  rw [boundaryFlux_contract_localizedCoordinateSecond
    e μ C F rho δ hE hrho hpos P Q x i s]

/-- The standard-plane `Lp` Hessian representatives retain the preceding
pointwise reflection identity.  Thus the contraction appearing in
coefficient absorption is represented by a concrete odd extension rather
than by an unrelated measurable function. -/
theorem standardCoefficient_contract_standardSecond_refl_ae
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (u : WholePlaneWeakW22)
    (hu : ∀ k l, u.second k l =
      HalfSpaceDirichletOddExtension.oddExtendSecond h k l) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.standardCoefficient
        e C F P kl.1 kl.2 y *
      WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
        (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u kl.1 kl.2 y) =ᵐ[volume]
      (fun y ↦ HalfSpaceDirichletOddExtension.oddExtendValue
        (fun q ↦ ∑ kl : Fin 2 × Fin 2,
          FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
            e C F P kl.1 kl.2 q * h kl.1 kl.2 q)
        (FullChartBoundaryH2Rellich.planeEquiv.symm y)) := by
  have hs : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ k l : Fin 2,
        WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
            (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u k l y =
          u.second k l (FullChartBoundaryH2Rellich.planeEquiv.symm y) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro l
    filter_upwards [WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond_refl_coe_ae
      u k l] with y hy
    simpa [AffineHaarWeakTransport.affine_symm_apply] using hy
  filter_upwards [hs] with y hsy
  simp_rw [hsy, hu]
  exact wholePlaneCoefficient_contract_oddExtendSecond e C F P h
    (FullChartBoundaryH2Rellich.planeEquiv.symm y)

/-- Correctly ordered normalized boundary carrier: localize the genuine
upper Green packet, normalize that one-sided packet, and only then perform
the zero-trace odd continuation. -/
noncomputable def localizedNormalizedOddExtension {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) : WholePlaneWeakW22 :=
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let NG := normalizedUpperGreen e C F (P i) G
  let htr := localizedCoordinateGreen_trace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let hntr := normalizedUpperGreen_zero_traces e C F (P i) G htr.1 htr.2
  HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    NG hntr.1 hntr.2

/-- On the upper half-plane, transporting a normalized odd Hessian back by
the inverse normalizer recovers the original one-sided Hessian. -/
theorem transportedSecond_symm_normalizedOdd_ae
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) (k l : Fin 2) :
    let L := boundaryNormalizerEquiv e C F P
    let NG := normalizedUpperGreen e C F P G
    let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
    let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
      NG hz.1 hz.2
    ((transportedSecond L.symm W k l : Lp ℝ 2 volume) : CoordinatePlane → ℝ) =ᵐ[
      volume.restrict upperHalfPlane] h k l := by
  dsimp only
  let L := boundaryNormalizerEquiv e C F P
  let NG := normalizedUpperGreen e C F P G
  let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
  let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    NG hz.1 hz.2
  filter_upwards [ae_restrict_of_ae (transportedSecond_coe_ae L.symm W k l),
    ae_restrict_mem measurableSet_upperHalfPlane] with x hx hxu
  rw [hx]
  have hLxu : L x ∈ upperHalfPlane := by
    change 0 ≤ (L x) 0
    rw [show (L x) 0 = x 0 by simp [L]]
    exact hxu
  rw [show (affine L.symm 0).symm x = L x by
    simp [AffineHaarWeakTransport.affine_symm_apply]]
  dsimp only [W, NG,
    HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22]
  change transformedSecondValue L.symm
    (fun i j ↦ HalfSpaceDirichletOddExtension.oddExtendSecond
      (normalizedUpperSecond e C F P h) i j (L x)) k l = h k l x
  simp_rw [HalfSpaceDirichletOddExtension.oddExtendSecond,
    HalfSpaceDirichletOddExtension.oddJetExtension_of_mem_upper _ _ hLxu]
  exact transformedSecondValue_symm_normalizedUpperSecond e C F P h x k l

/-- The original upper Hessian norm is bounded by the whole-plane inverse
transport of its normalized odd continuation. -/
theorem eLpNorm_second_le_transportedSecond_symm
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) (k l : Fin 2) :
    let L := boundaryNormalizerEquiv e C F P
    let NG := normalizedUpperGreen e C F P G
    let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
    let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
      NG hz.1 hz.2
    (eLpNorm (h k l) 2 (volume.restrict upperHalfPlane)).toReal ≤
      ‖transportedSecond L.symm W k l‖ := by
  dsimp only
  let L := boundaryNormalizerEquiv e C F P
  let NG := normalizedUpperGreen e C F P G
  let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
  let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    NG hz.1 hz.2
  have he := transportedSecond_symm_normalizedOdd_ae e C F P G hv ht k l
  rw [← eLpNorm_congr_ae he, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp (transportedSecond L.symm W k l)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Explicit product of the inverse-normalizer Hessian factor and the final
standard-plane transport factor. -/
def inverseNormalizedHessianFactor
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (k l : Fin 2) : ℝ :=
  secondTransportNormFactor L.symm k l *
    ((haarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure CoordinatePlane)
      FullChartBoundaryH2Rellich.planeEquiv.symm)⁻¹).toReal ^ (1 / (2 : ℝ))

/-- Each original upper-half-plane Hessian norm is controlled by the four
standard-plane Hessian norms of the normalized odd carrier. -/
theorem eLpNorm_second_le_sum_standardSecond
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) (k l : Fin 2) :
    let L := boundaryNormalizerEquiv e C F P
    let NG := normalizedUpperGreen e C F P G
    let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
    let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
      NG hz.1 hz.2
    (eLpNorm (h k l) 2 (volume.restrict upperHalfPlane)).toReal ≤
      inverseNormalizedHessianFactor L k l *
        ∑ a : Fin 2, ∑ b : Fin 2,
          ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
            (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W a b‖ := by
  dsimp only
  let L := boundaryNormalizerEquiv e C F P
  let NG := normalizedUpperGreen e C F P G
  let hz := normalizedUpperGreen_zero_traces e C F P G hv ht
  let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    NG hz.1 hz.2
  let B := ((haarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure CoordinatePlane)
      FullChartBoundaryH2Rellich.planeEquiv.symm)⁻¹).toReal ^ (1 / (2 : ℝ))
  let S := ∑ a : Fin 2, ∑ b : Fin 2,
    ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
      (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W a b‖
  have hupper := eLpNorm_second_le_transportedSecond_symm e C F P G hv ht k l
  have htransport := norm_transportedSecond_le_sum_secondL2 L.symm W k l
  have hslots : (∑ a : Fin 2, ∑ b : Fin 2,
      ‖WholePlaneWeakW22Elliptic.secondL2 W a b‖) ≤ B * S := by
    calc
      _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, B *
          ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
            (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W a b‖ := by
        gcongr with a b
        exact WholePlaneWeakW22NormalizedIdentityEstimate.norm_secondL2_le_standardSecond_refl
          W a b
      _ = B * S := by
        simp only [S, Fin.sum_univ_two]
        ring
  calc
    _ ≤ ‖transportedSecond L.symm W k l‖ := hupper
    _ ≤ secondTransportNormFactor L.symm k l *
        (∑ a : Fin 2, ∑ b : Fin 2,
          ‖WholePlaneWeakW22Elliptic.secondL2 W a b‖) := htransport
    _ ≤ secondTransportNormFactor L.symm k l * (B * S) :=
      mul_le_mul_of_nonneg_left hslots (by
        unfold secondTransportNormFactor
        positivity)
    _ = inverseNormalizedHessianFactor L k l * S := by
      unfold inverseNormalizedHessianFactor
      dsimp [B]
      ring
    _ = _ := by rfl

/-- The corrected-order construction supplies genuine whole-plane weak
second derivative identities in every ordered pair of coordinate directions. -/
theorem localizedNormalizedOddExtension_weak_second {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) (k l : Fin 2) :
    let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    WeakDeriv.HasWeakLineDerivAt volume (W.first k) (W.second k l)
      (coordinateAxis l) := by
  exact (localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i).weak_second k l

/-- The corrected-order carrier has the compact support obtained by first
normalizing the physical buffer and then reflecting that normalized set. -/
theorem localizedNormalizedOddExtension_zero_off_buffer {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let L := boundaryNormalizerEquiv e C F (P i)
    let S := affine L 0 '' (T '' (P i).buffer)
    let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∀ᵐ y ∂(volume : Measure CoordinatePlane),
      y ∉ HalfSpaceDirichletOddExtension.oddReflectedSupport S →
        W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let L := boundaryNormalizerEquiv e C F (P i)
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let NG := normalizedUpperGreen e C F (P i) G
  let htr := localizedCoordinateGreen_trace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let hntr := normalizedUpperGreen_zero_traces e C F (P i) G htr.1 htr.2
  have hz := localizedCoordinateGreen_zero_off_buffer
    e μ C F rho δ hE hrho hpos P Q x i
  have hnz := normalizedUpperGreen_zero_ae_outside_image e C F (P i) G hz
  have H := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside
    NG hntr.1 hntr.2 hnz
  simpa only [localizedNormalizedOddExtension, G, NG, htr, hntr, T, L] using H

/-- After the genuine frozen boundary normalization, all four displayed
second slots remain the weak derivatives of the same localized value. -/
theorem localizedNormalized_weak_second {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) (k l : Fin 2) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := boundaryNormalizerEquiv e C F (P i)
    WeakDeriv.HasWeakSecondLineDerivAt volume
      (transportedValue L W) (transportedFirst L W k) (transportedSecond L W k l)
      (coordinateAxis k) (coordinateAxis l) := by
  exact transported_weak_second _ _ _ _

/-- The normalized localized carrier has a compact common support obtained
by first reflecting the physical patch buffer and then applying the frozen
boundary normalizer. -/
theorem exists_compact_normalized_support {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := boundaryNormalizerEquiv e C F (P i)
    ∃ K : Set CoordinatePlane, IsCompact K ∧
      ∀ᵐ y ∂volume, y ∉ K →
        (transportedValue L W : CoordinatePlane → ℝ) y = 0 ∧
          (∀ k, (transportedFirst L W k : CoordinatePlane → ℝ) y = 0) ∧
            ∀ k l, (transportedSecond L W k l : CoordinatePlane → ℝ) y = 0 := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := boundaryNormalizerEquiv e C F (P i)
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let S := HalfSpaceDirichletOddExtension.oddReflectedSupport (T '' (P i).buffer)
  have hTK : IsCompact (T '' (P i).buffer) := (P i).compact_buffer.image T.continuous
  have hS : IsCompact S := HalfSpaceDirichletOddExtension.oddReflectedSupport_compact hTK
  have hz : ∀ᵐ y ∂(volume : Measure CoordinatePlane), y ∉ S →
      W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 :=
    localizedOddExtension_zero_off_buffer e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
  refine ⟨affine L 0 '' S, hS.image (affine L 0).continuous, ?_⟩
  exact transported_zero_ae_outside L W hz

/-- Every genuine partition-localized zero-trace boundary carrier satisfies
the explicit whole-plane identity-matrix Fourier estimate after frozen
boundary normalization. -/
theorem sum_norm_normalizedSecond_le_identity {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := boundaryNormalizerEquiv e C F (P i)
    (∑ kl : Fin 2 × Fin 2,
      ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
        L W kl.1 kl.2‖) ≤
      4 * (2 * Real.pi) ^ 2 *
        (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
          ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
            ‖FrozenEllipticDistributionH2.frozenReading
              (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (fun k l ↦ RealLaplacianH2.complexifyL2
                (WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
                  L W k l))‖) := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := boundaryNormalizerEquiv e C F (P i)
  obtain ⟨K, hK, hz⟩ := exists_compact_normalized_support
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  exact WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_identity
    L W hK hz

/-- The same identity-matrix Fourier estimate for the corrected-order
carrier.  The only remaining linear transport is the identity map used by
the standard-plane interface. -/
theorem sum_norm_correctedNormalizedSecond_le_identity {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
    (∑ kl : Fin 2 × Fin 2,
      ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
        L W kl.1 kl.2‖) ≤
      4 * (2 * Real.pi) ^ 2 *
        (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
          ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
            ‖FrozenEllipticDistributionH2.frozenReading
              (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (fun k l ↦ RealLaplacianH2.complexifyL2
                (WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
                  L W k l))‖) := by
  let Tc := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let Ln := boundaryNormalizerEquiv e C F (P i)
  let S := affine Ln 0 '' (Tc '' (P i).buffer)
  let K := HalfSpaceDirichletOddExtension.oddReflectedSupport S
  let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  have hTc : IsCompact (Tc '' (P i).buffer) :=
    (P i).compact_buffer.image Tc.continuous
  have hS : IsCompact S := hTc.image (affine Ln 0).continuous
  have hK : IsCompact K :=
    HalfSpaceDirichletOddExtension.oddReflectedSupport_compact hS
  have hz : ∀ᵐ y ∂(volume : Measure CoordinatePlane), y ∉ K →
      W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 :=
    localizedNormalizedOddExtension_zero_off_buffer
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  let A := affine L 0
  have hAK : IsCompact (A '' K) := hK.image A.continuous
  have hzA := transported_zero_ae_outside L W hz
  exact WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_identity
    L W hAK hzA

/-- Quantitative local boundary absorption for every genuine localized
zero-trace carrier.  The remaining output `R` is the reflected normalized
variable principal reading; a later geometric identity relates it to the
localized original Laplacian and cutoff commutators. -/
theorem exists_variableReading_and_normalizedSecond_bound {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F (P i) y k l -
        frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := boundaryNormalizerEquiv e C F (P i)
    ∃ R : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (R : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (fun y ↦ ∑ kl : Fin 2 × Fin 2,
          FullChartBoundaryNormalizedCoefficient.standardCoefficient
            e C F (P i) kl.1 kl.2 y *
          WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
            L W kl.1 kl.2 y) ∧
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ + ‖R‖) := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := boundaryNormalizerEquiv e C F (P i)
  obtain ⟨K, hK, hz⟩ := exists_compact_normalized_support
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  obtain ⟨R, hR, herr⟩ :=
    FullChartBoundaryNormalizedCoefficient.exists_standardVariableReading
      e C F (P i) ε hε hclose
        (WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond L W)
  refine ⟨R, hR, ?_⟩
  exact WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_variableReading
    L W hK hz R
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F (P i)) * ε) herr hsmall

/-- Variable-coefficient absorption for the corrected-order normalized odd
carrier.  The coefficient field and Hessian now live in the same normalized
coordinates before reflection. -/
theorem exists_correctedVariableReading_and_normalizedSecond_bound {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F (P i) y k l -
        frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2) :
    let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
    ∃ R : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (R : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (fun y ↦ ∑ kl : Fin 2 × Fin 2,
          FullChartBoundaryNormalizedCoefficient.standardCoefficient
            e C F (P i) kl.1 kl.2 y *
          WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
            L W kl.1 kl.2 y) ∧
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ + ‖R‖) := by
  let Tc := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let Ln := boundaryNormalizerEquiv e C F (P i)
  let S := affine Ln 0 '' (Tc '' (P i).buffer)
  let K := HalfSpaceDirichletOddExtension.oddReflectedSupport S
  let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  have hTc : IsCompact (Tc '' (P i).buffer) :=
    (P i).compact_buffer.image Tc.continuous
  have hS : IsCompact S := hTc.image (affine Ln 0).continuous
  have hK : IsCompact K :=
    HalfSpaceDirichletOddExtension.oddReflectedSupport_compact hS
  have hz : ∀ᵐ y ∂(volume : Measure CoordinatePlane), y ∉ K →
      W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 :=
    localizedNormalizedOddExtension_zero_off_buffer
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  let A := affine L 0
  have hAK : IsCompact (A '' K) := hK.image A.continuous
  have hzA := transported_zero_ae_outside L W hz
  obtain ⟨R, hR, herr⟩ :=
    FullChartBoundaryNormalizedCoefficient.exists_standardVariableReading
      e C F (P i) ε hε hclose
        (WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond L W)
  refine ⟨R, hR, ?_⟩
  exact WholePlaneWeakW22NormalizedIdentityEstimate.sum_norm_standardSecond_le_variableReading
    L W hAK hzA R
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F (P i)) * ε) herr hsmall

/-- The absorbed reading for the corrected carrier can be chosen with its
exact geometric meaning exposed: it is the standard-plane representative
of the odd extension of the normalized upper principal contraction. -/
theorem exists_correctedVariableReading_identified {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F (P i) y k l -
        frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2) :
    let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
    ∃ R : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (R : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        (fun y ↦ HalfSpaceDirichletOddExtension.oddExtendValue
          (fun q ↦ ∑ kl : Fin 2 × Fin 2,
            FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
              e C F (P i) kl.1 kl.2 q *
            normalizedUpperSecond e C F (P i)
              (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i)
              kl.1 kl.2 q)
          (FullChartBoundaryH2Rellich.planeEquiv.symm y)) ∧
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ + ‖R‖) := by
  let W := localizedNormalizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  obtain ⟨R, hR, hbound⟩ :=
    exists_correctedVariableReading_and_normalizedSecond_bound
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread
        x hx i ε hε hclose hsmall
  refine ⟨R, ?_, hbound⟩
  have hu : ∀ k l, W.second k l =
      HalfSpaceDirichletOddExtension.oddExtendSecond
        (normalizedUpperSecond e C F (P i)
          (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i)) k l := by
    intro k l
    rfl
  have hp := standardCoefficient_contract_standardSecond_refl_ae
    e C F (P i)
      (normalizedUpperSecond e C F (P i)
        (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i)) W hu
  exact hR.trans hp

end SteklovLean.FullChartBoundaryNormalizedOddExtension

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension_weak_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension_weak_second

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension_zero_off_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.localizedNormalizedOddExtension_zero_off_buffer

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_compact_normalized_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_compact_normalized_support

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.sum_norm_normalizedSecond_le_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.sum_norm_normalizedSecond_le_identity

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_variableReading_and_normalizedSecond_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_variableReading_and_normalizedSecond_bound

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.sum_norm_correctedNormalizedSecond_le_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.sum_norm_correctedNormalizedSecond_le_identity

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_correctedVariableReading_and_normalizedSecond_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_correctedVariableReading_and_normalizedSecond_bound

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedUpperSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedUpperSecond

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedUpperSecond_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedUpperSecond_of_mem

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.wholePlaneCoefficient_contract_oddExtendSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.wholePlaneCoefficient_contract_oddExtendSecond

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.standardCoefficient_contract_standardSecond_refl_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.standardCoefficient_contract_standardSecond_refl_ae

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.transportedSecond_symm_normalizedOdd_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.transportedSecond_symm_normalizedOdd_ae

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.eLpNorm_second_le_transportedSecond_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.eLpNorm_second_le_transportedSecond_symm

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.inverseNormalizedHessianFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.inverseNormalizedHessianFactor

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.eLpNorm_second_le_sum_standardSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.eLpNorm_second_le_sum_standardSecond

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_correctedVariableReading_identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.exists_correctedVariableReading_identified

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedLocalizedSecond_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddExtension.supportedUpperCoefficient_contract_normalizedLocalizedSecond_of_mem
