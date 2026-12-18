module

public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.FullChartWeakLocalization
public import SteklovLean.FiniteL2Gluing
public import SteklovLean.BoundaryLinePeriodization

@[expose] public section

/-!
# Bounded localization of the actual physical boundary L²

The inverse genuine chart transfers a physical L² class to the intrinsic length-weighted
line. The geometric lower density bound gives unweighted local L². Multiplying
by a continuous compact localization and extending by zero gives a bounded
operator on the full line, with literal readings for arbitrary representatives.
Periodization then yields the actual local circle L² reading.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryL2Localization

open BoundaryInteriorAtlas FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianBoundaryLengthMeasure RiemannianPhysicalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2 BoundaryLinePeriodization
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (z : E) (c : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {S : Set M} (hS : IsCompact S)
  (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
  (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
  (χ : ℝ → ℝ) (hχ : Continuous χ)
  (hχS : tsupport χ ⊆ boundaryCoordinate e z c '' S)

local notation "ν" => boundaryMeasure e C g hboundary
local notation "σ" => Measure.restrict (boundaryMeasure e C g hboundary) S
local notation "T" => boundaryCoordinate e z c '' S
local notation "λ" => lengthMeasure e z c g (boundaryCoordinate e z c '' S)

include hz hS hSc hSb hχ hχS in
/-- Physical geometry constructs a bounded line localization, with its exact
pointwise product reading for every representative of every physical L² class. -/
theorem exists_lineLocalization :
    ∃ (L : BoundaryL2 e C g hboundary →L[ℝ] LineL2) (B : ℝ),
      0 ≤ B ∧ (∀ v, ‖L v‖ ≤ B * ‖v‖) ∧
      ∀ (v : BoundaryL2 e C g hboundary) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (L v : ℝ → ℝ) =ᵐ[volume] fun t ↦ χ t * q (physicalPoint e z c t) := by
  have hT := isCompact_coordinate_image e z c hS hSc
  have hD : T ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  obtain ⟨a, b, ha, hab, hlo, hhi⟩ := exists_lengthMeasure_comparison e z c g hz hT hD
  have ha0 : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hdom : volume.restrict T ≤ (ENNReal.ofReal a)⁻¹ • λ := by
    calc
      _ = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • volume.restrict T) := by
        rw [smul_smul, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := by gcongr
  have hfinite : (ENNReal.ofReal a)⁻¹ ≠ (⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr ha0
  have hrestrict : σ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using Measure.restrict_le_self
  let R : BoundaryL2 e C g hboundary →L[ℝ] Lp ℝ 2 σ :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hrestrict
  let J := pieceEquiv e C g hboundary z c hz hS hSc hSb
  let U : Lp ℝ 2 λ →L[ℝ] Lp ℝ 2 (volume.restrict T) :=
    Lp.LpToLpOfMeasureLeSMul hfinite hdom
  let A := FullChartWeakLocalization.compactMultiplier volume hT χ hχ
  let Z := FiniteL2Gluing.extend volume hT.measurableSet (Subset.refl T)
  let L := Z.comp (A.comp (U.comp (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp R)))
  refine ⟨L, ‖L‖, norm_nonneg _, L.le_opNorm, ?_⟩
  intro v q hv
  have hR : (R v : M → ℝ) =ᵐ[σ] q :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hrestrict v).trans
      ((Measure.absolutelyContinuous_of_le_smul hrestrict).ae_eq hv)
  have hJ : (J.symm (R v) : ℝ → ℝ) =ᵐ[λ] q ∘ physicalPoint e z c :=
    (pieceEquiv_symm_coe_ae e C g hboundary z c hz hS hSc hSb (R v)).trans
      ((ae_physicalPoint_iff e C g hboundary z c hz hS hSc hSb
        (fun p ↦ (R v : M → ℝ) p = q p)).mp hR)
  have hU : (U (J.symm (R v)) : ℝ → ℝ) =ᵐ[volume.restrict T] q ∘ physicalPoint e z c :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul hfinite hdom (J.symm (R v))).trans
      ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq hJ)
  have hA := FullChartWeakLocalization.compactMultiplier_coe_ae volume hT χ hχ _ hU
  filter_upwards [FiniteL2Gluing.extend_coe_ae volume hT.measurableSet (Subset.refl T)
    (A (U (J.symm (R v)))), ae_imp_of_ae_restrict hA] with t ht hmul
  change (Z (A (U (J.symm (R v)))) : ℝ → ℝ) t = _
  rw [ht]
  by_cases htT : t ∈ T
  · rw [indicator_of_mem htT]
    exact hmul htT
  · rw [indicator_of_notMem htT]
    have hzero : χ t = 0 := notMem_support.mp (fun h ↦ htT (hχS (subset_tsupport χ h)))
    simp only [hzero, zero_mul]

include hz hS hSc hSb hχ hχS in
set_option maxHeartbeats 400000 in
/-- The actual normalized-circle localization is bounded and reads the
same physical class times the prescribed true line weight. -/
theorem exists_circleLocalization {scale : ℝ} (hs : 0 < scale) :
    ∃ (L : BoundaryL2 e C g hboundary →L[ℝ] BoundaryRealL2.CircleL2) (B : ℝ),
      0 ≤ B ∧ (∀ v, ‖L v‖ ≤ B * ‖v‖) ∧
      ∀ (v : BoundaryL2 e C g hboundary) (q : M → ℝ), (v : M → ℝ) =ᵐ[ν] q →
        (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ χ (parameter scale θ) * q (physicalPoint e z c (parameter scale θ)) := by
  obtain ⟨L, B, hB, hbound, hread⟩ := exists_lineLocalization e C g hboundary z c hz hS hSc hSb χ hχ hχS
  let A := (periodize hs).comp L
  refine ⟨A, ‖periodize hs‖ * B, mul_nonneg (norm_nonneg _) hB, ?_, ?_⟩
  · intro v
    exact ((periodize hs).le_opNorm (L v)).trans
      ((mul_le_mul_of_nonneg_left (hbound v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  · intro v q hv
    have h := periodize_coe_ae hs (L v) (hread v q hv)
    exact h

end SteklovLean.RiemannianBoundaryL2Localization

section AxiomCheck

/-- info: 'SteklovLean.RiemannianBoundaryL2Localization.exists_lineLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryL2Localization.exists_lineLocalization

/-- info: 'SteklovLean.RiemannianBoundaryL2Localization.exists_circleLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryL2Localization.exists_circleLocalization

end AxiomCheck
