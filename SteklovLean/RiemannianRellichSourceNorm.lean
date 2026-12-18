module

public import SteklovLean.RiemannianBoundaryGreenTransport
public import SteklovLean.HalfSpaceCutoffDivergenceLocality

@[expose] public section

/-! # Exact intrinsic Rellich source norm for the Robin inner cutoff
The two outer coefficient localizations agree on the full inner-cutoff
source, by the existing cutoff-divergence locality theorem. The normalized
source retains its positive bulk Jacobian factor and the previous L² bound.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function MeasureTheory Filter
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRellichSourceNorm
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceGreenMultiplier
open HalfSpaceLocalFluxDivergence AffineHaarWeakTransport
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryRellichCoefficient
open RiemannianBoundaryGreenTransport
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



local notation "μ" => volume.restrict upperHalfPlane

/-- Full source of the genuinely normalized first and second fields. -/
def source (P : Patch I C) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  divergence (fun i j x ↦ normalizedCoefficient e C P x i j)
    (normalizedUpperFirst e C P J) (normalizedUpperSecond e C P H)

def factor (P : Patch I C) : ℝ :=
  ((frozenBoundaryFluxMatrix e C P 0 0)⁻¹)^2 *
    ((haarFactor (volume : Measure CoordinatePlane) volume (boundaryNormalizerEquiv e C P)).toReal)⁻¹

theorem factor_pos (P : Patch I C) : 0 < factor e C P := by
  have hs := frozenBoundaryFluxMatrix_zero_zero_pos e C P
  have hj : 0 < (haarFactor (volume : Measure CoordinatePlane) volume
      (boundaryNormalizerEquiv e C P)).toReal :=
    ENNReal.toReal_pos (haarFactor_pos _ _ _).ne' (haarFactor_ne_top _ _ _)
  unfold factor
  positivity

/-- Exact source L² norm under the actual normalizer; no unit-Jacobian
assumption or Hessian norm is introduced. -/
theorem source_memLp_integral (P : Patch I C)
    (J : Fin 2 → CoordinatePlane → ℝ) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hD : MemLp (divergence (fun i j x ↦ localizedFluxMatrix e C P x i j) J H) 2 μ) :
    MemLp (source e C P J H) 2 μ ∧
    (∫ x, source e C P J H x ^ 2 ∂μ) = factor e C P *
      ∫ x, divergence (fun i j x ↦ localizedFluxMatrix e C P x i j) J H x ^ 2 ∂μ := by
  let L := boundaryNormalizerEquiv e C P
  let D := divergence (fun i j x ↦ localizedFluxMatrix e C P x i j) J H
  have himage : affine L 0 '' upperHalfPlane = upperHalfPlane := by
    calc
      _ = L '' upperHalfPlane := by
        apply Set.image_congr
        intro x _
        simp only [affine_apply, add_zero]
      _ = _ := boundaryNormalizerEquiv_image_upperHalfPlane e C P
  have hcomp : MemLp (fun y ↦ D (L.symm y)) 2 μ := by
    have h := (AffineRestrictedIntegration.memLp volume volume L 0 upperHalfPlane D 2).mp hD
    simpa only [himage, Function.comp_def, affine_symm_apply, sub_zero] using h
  have hsource : MemLp (source e C P J H) 2 μ := by
    apply (hcomp.const_mul (frozenBoundaryFluxMatrix e C P 0 0)⁻¹).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with y hy
    exact (source_transport e C P J H hy).symm
  refine ⟨hsource, ?_⟩
  have ht := (AffineRestrictedIntegration.integrable_integral volume volume L 0 upperHalfPlane
    (fun x ↦ D x ^ 2)).2
  simp only [himage, affine_symm_apply, sub_zero] at ht
  have hj : (haarFactor (volume : Measure CoordinatePlane) volume L).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(haarFactor_pos _ _ _).ne', haarFactor_ne_top _ _ _⟩
  have hi : (∫ y in upperHalfPlane, D (L.symm y) ^ 2) =
      (haarFactor (volume : Measure CoordinatePlane) volume L).toReal⁻¹ * ∫ x in upperHalfPlane, D x ^ 2 := by
    rw [ht]
    field_simp [hj]
  calc
    (∫ y, source e C P J H y ^ 2 ∂μ) =
        ∫ y in upperHalfPlane, ((frozenBoundaryFluxMatrix e C P 0 0)⁻¹)^2 * D (L.symm y) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with y hy
      rw [source, source_transport e C P J H hy, mul_pow]
    _ = _ := by
      rw [integral_const_mul, hi]
      simp only [factor, L, D, mul_assoc]

/-- The exact outer coefficient already used by the Robin construction. -/
def outerCoefficient (P : Patch I C) (χ : CoordinatePlane → ℝ)
    (i j : Fin 2) (x : CoordinatePlane) : ℝ :=
  χ x * RiemannianChartFlux.fluxCoeff I (halfSpaceBasis e) (C.centres P.chartIndex) i j
    ((extChartAt I (C.centres P.chartIndex)).symm
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))

/-- Agreement on the inner support suffices for the FULL product source.
The old locality proof handles its boundary, including ordered second slots. -/
theorem cutoff_divergence_eq (P : Patch I C) (χ a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hχ : ∀ x ∈ tsupport a, χ x = 1)
    (hcut : ∀ x ∈ tsupport a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane) :
    divergence (fun i j z ↦ localizedFluxMatrix e C P z i j)
        (mulFirst a f J) (mulSecond a f J H) x =
      divergence (outerCoefficient e C P χ) (mulFirst a f J) (mulSecond a f J H) x := by
  apply HalfSpaceCutoffDivergenceLocality.divergence_eq _ _ a ha _ f J H x
  intro z hz i j
  change P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm z) * _ +
    (1 - P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm z)) * _ = χ z * _
  rw [hcut z hz, hχ z hz, sub_self, zero_mul, add_zero]
  rfl

/-- The previous Robin source bound transfers with its exact geometry-only
factor. Only original compact zeroth/first masses occur in the input bound. -/
theorem cutoff_source_bound (P : Patch I C) (χ a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hχ : ∀ x ∈ tsupport a, χ x = 1)
    (hcut : ∀ x ∈ tsupport a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hD : MemLp (divergence (outerCoefficient e C P χ) (mulFirst a f J) (mulSecond a f J H)) 2 μ)
    {B : ℝ} (hB : (∫ x, divergence (outerCoefficient e C P χ)
      (mulFirst a f J) (mulSecond a f J H) x ^ 2 ∂μ) ≤ B) :
    MemLp (source e C P (mulFirst a f J) (mulSecond a f J H)) 2 μ ∧
    (∫ x, source e C P (mulFirst a f J) (mulSecond a f J H) x ^ 2 ∂μ) ≤ factor e C P * B := by
  have he := funext (cutoff_divergence_eq e C P χ a ha hχ hcut f J H)
  have hD' : MemLp (divergence (fun i j x ↦ localizedFluxMatrix e C P x i j)
      (mulFirst a f J) (mulSecond a f J H)) 2 μ := by rw [he]; exact hD
  obtain ⟨hm, hi⟩ := source_memLp_integral e C P (mulFirst a f J) (mulSecond a f J H) hD'
  refine ⟨hm, ?_⟩
  rw [hi, he]
  exact mul_le_mul_of_nonneg_left hB (factor_pos e C P).le

end SteklovLean.RiemannianRellichSourceNorm

/-- info: 'SteklovLean.RiemannianRellichSourceNorm.source_memLp_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichSourceNorm.source_memLp_integral

/-- info: 'SteklovLean.RiemannianRellichSourceNorm.cutoff_divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichSourceNorm.cutoff_divergence_eq

/-- info: 'SteklovLean.RiemannianRellichSourceNorm.cutoff_source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichSourceNorm.cutoff_source_bound
