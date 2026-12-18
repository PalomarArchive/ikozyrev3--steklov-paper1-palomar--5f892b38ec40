module

public import SteklovLean.FullChartGlobalBoundaryMeasure
public import SteklovLean.AEL2Pullback

@[expose] public section

/-!
# Actual L² transport on compact physical boundary pieces

The true chart and its inverse identify the speed-weighted parameter L²
with the restriction of the canonical physical boundary L². The identification
is isometric and respects arbitrary a.e. representatives. Compactness also
gives a bounded operator from the original unweighted line L² to this piece.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryPieceL2

open BoundaryInteriorAtlas FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLengthMeasure FullChartPhysicalBoundaryMeasure FullChartGlobalBoundaryMeasure
open FullChartAffineWeakJet ImmersionCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (z : E) (c : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {S : Set M} (hS : IsCompact S)
  (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
  (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)

local notation "pieceMeasure" => Measure.restrict (boundaryMeasure e C F hboundary) S
local notation "paramMeasure" => lengthMeasure e z c F (boundaryCoordinate e z c '' S)

include hz hS hSc hSb in
theorem transport :
    AEMeasurable (boundaryCoordinate e z c) pieceMeasure ∧
    (pieceMeasure).map (boundaryCoordinate e z c) = paramMeasure ∧
    AEMeasurable (physicalPoint e z c) paramMeasure ∧
    (paramMeasure).map (physicalPoint e z c) = pieceMeasure ∧
    boundaryCoordinate e z c ∘ physicalPoint e z c =ᵐ[paramMeasure] id ∧
    physicalPoint e z c ∘ boundaryCoordinate e z c =ᵐ[pieceMeasure] id := by
  have hT := isCompact_coordinate_image e z c hS hSc
  have hD : boundaryCoordinate e z c '' S ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  have hgc : ContinuousOn (physicalPoint e z c) (boundaryCoordinate e z c '' S) :=
    fun _ ht ↦ (contMDiffAt_physicalPoint_smooth e z c hz (hD ht)).continuousAt.continuousWithinAt
  have hg : AEMeasurable (physicalPoint e z c) paramMeasure :=
    (hgc.aemeasurable hT.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hc : ContinuousOn (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c) S :=
    (continuousOn_extChartAt _).mono (fun p hp ↦ by simpa only [extChartAt_source] using hSc hp)
  have hf : AEMeasurable (boundaryCoordinate e z c) pieceMeasure :=
    (((continuous_apply 1).comp_continuousOn ((coordinateFrame e).continuous.comp_continuousOn hc)).sub
      continuousOn_const).aemeasurable hS.measurableSet
  have hmapg : (paramMeasure).map (physicalPoint e z c) = pieceMeasure := by
    rw [← restrict_piece e z c F hz hS.measurableSet hSc hSb,
      ← (boundaryMeasure_spec e C F hboundary).2.2 c z hz,
      Measure.restrict_restrict_of_subset hSc]
  have hfg : boundaryCoordinate e z c ∘ physicalPoint e z c =ᵐ[paramMeasure] id := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem hT.measurableSet] with t ht
    exact boundaryCoordinate_physicalPoint e z c (hD ht)
  have hgf : physicalPoint e z c ∘ boundaryCoordinate e z c =ᵐ[pieceMeasure] id := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact physicalPoint_boundaryCoordinate e z c hz (hSc hp) (hSb hp)
  have hmapf : (pieceMeasure).map (boundaryCoordinate e z c) = paramMeasure := by
    have hf' : AEMeasurable (boundaryCoordinate e z c) ((paramMeasure).map (physicalPoint e z c)) :=
      hmapg.symm ▸ hf
    rw [← hmapg, hf'.map_map_of_aemeasurable hg, Measure.map_congr hfg, Measure.map_id]
  exact ⟨hf, hmapf, hg, hmapg, hfg, hgf⟩

/-- The actual coordinate identifies weighted parameter L² and physical piece L² isometrically. -/
def pieceEquiv : Lp ℝ 2 paramMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 pieceMeasure :=
  let h := transport e C F hboundary z c hz hS hSc hSb
  AEL2Pullback.equiv h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- The physical representative is the original parameter field in the actual chart. -/
theorem pieceEquiv_coe_ae (v : Lp ℝ 2 paramMeasure) :
    (pieceEquiv e C F hboundary z c hz hS hSc hSb v : M → ℝ) =ᵐ[pieceMeasure]
      (v : ℝ → ℝ) ∘ boundaryCoordinate e z c := by
  let h := transport e C F hboundary z c hz hS hSc hSb
  exact AEL2Pullback.equiv_coe_ae h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 v

/-- Changing the parameter representative on a null set leaves the physical reading unchanged. -/
theorem pieceEquiv_rep (v : Lp ℝ 2 paramMeasure) {q : ℝ → ℝ} (hv : (v : ℝ → ℝ) =ᵐ[paramMeasure] q) :
    (pieceEquiv e C F hboundary z c hz hS hSc hSb v : M → ℝ) =ᵐ[pieceMeasure]
      q ∘ boundaryCoordinate e z c := by
  let h := transport e C F hboundary z c hz hS hSc hSb
  exact AEL2Pullback.pullback_rep h.1 h.2.1 v hv

/-- The inverse L² identification reads the same physical field along the actual boundary curve. -/
theorem pieceEquiv_symm_coe_ae (v : Lp ℝ 2 pieceMeasure) :
    ((pieceEquiv e C F hboundary z c hz hS hSc hSb).symm v : ℝ → ℝ) =ᵐ[paramMeasure]
      (v : M → ℝ) ∘ physicalPoint e z c := by
  let h := transport e C F hboundary z c hz hS hSc hSb
  exact AEL2Pullback.pullback_coe_ae h.2.2.1 h.2.2.2.1 v

include hz hS hSc hSb in
/-- Compact physical geometry gives a bounded transfer from the original line L²,
with one norm bound and literal readings for every a.e. representative. -/
theorem exists_lineToPiece :
    ∃ (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 pieceMeasure) (B : ℝ),
      0 ≤ B ∧ (∀ v, ‖T v‖ ≤ B * ‖v‖) ∧
      ∀ (v : Lp ℝ 2 (volume : Measure ℝ)) (q : ℝ → ℝ),
        (v : ℝ → ℝ) =ᵐ[volume] q → (T v : M → ℝ) =ᵐ[pieceMeasure] q ∘ boundaryCoordinate e z c := by
  have hD : boundaryCoordinate e z c '' S ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  obtain ⟨a, b, ha, hab, hlo, hhi⟩ := exists_lengthMeasure_comparison e z c F hz
    (isCompact_coordinate_image e z c hS hSc) hD
  have hdom : paramMeasure ≤ ENNReal.ofReal b • (volume : Measure ℝ) :=
    hhi.trans (by gcongr; exact Measure.restrict_le_self)
  let V : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 paramMeasure :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hdom
  let J := pieceEquiv e C F hboundary z c hz hS hSc hSb
  refine ⟨J.toContinuousLinearEquiv.toContinuousLinearMap.comp V, ‖V‖, norm_nonneg _, ?_, ?_⟩
  · intro v
    change ‖J (V v)‖ ≤ ‖V‖ * ‖v‖
    rw [J.norm_map]
    exact V.le_opNorm v
  · intro v q hv
    apply pieceEquiv_rep e C F hboundary z c hz hS hSc hSb (V v)
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hdom v).trans
      ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq hv)

include hz hS hSc hSb in
/-- Actual inverse coordinates transport arbitrary almost-everywhere predicates
in both directions, with no measurability assumption on the predicate. -/
theorem ae_physicalPoint_iff (p : M → Prop) :
    (∀ᵐ a ∂pieceMeasure, p a) ↔ ∀ᵐ t ∂paramMeasure, p (physicalPoint e z c t) := by
  have h := transport e C F hboundary z c hz hS hSc hSb
  have hg : Tendsto (physicalPoint e z c) (ae paramMeasure) (ae pieceMeasure) := by
    rw [← h.2.2.2.1]
    exact Measure.tendsto_ae_map h.2.2.1
  have hf : Tendsto (boundaryCoordinate e z c) (ae pieceMeasure) (ae paramMeasure) := by
    rw [← h.2.1]
    exact Measure.tendsto_ae_map h.1
  constructor
  · intro hp
    exact hg.eventually hp
  · intro hp
    filter_upwards [hf.eventually hp, h.2.2.2.2.2] with a ha he
    exact (congrArg p he).mp ha

end SteklovLean.FullChartBoundaryPieceL2

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.pieceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.pieceEquiv

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_rep

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_symm_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.pieceEquiv_symm_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.exists_lineToPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.exists_lineToPiece

/-- info: 'SteklovLean.FullChartBoundaryPieceL2.ae_physicalPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPieceL2.ae_physicalPoint_iff

end AxiomCheck
