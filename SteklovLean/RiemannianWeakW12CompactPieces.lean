module

public import SteklovLean.WeakW12FractionalBoundaryTrace
public import SteklovLean.RiemannianWeakW12Trace
public import SteklovLean.RiemannianBoundaryCircleToPiece

@[expose] public section

/-! # Compact traces in actual physical boundary-piece L²
Geometry chooses a common scale fitting both the actual approximations and the
physical parameter window. Bounded inverse periodization then recovers exactly
the existing weak trace on the physical piece, for every weak input.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianWeakW12CompactPieces
open WeakW12Carrier RiemannianWeakW12Trace WeakW12FractionalBoundaryTrace
open FullChartAffineWeakJet BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalBoundaryMeasure RiemannianBoundaryCircleToPiece
open BoundaryCircle BoundaryLineFourierReading BoundaryLinePeriodization

open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary
  coreBoundary_subset_source iUnion_coreBoundary)
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)
open WeakW12GlobalTrace (patchTrace)

private def singleSynthesis : ConjugateSymmetricFiniteHs Unit 0 →L[ℝ] BoundaryRealL2.CircleL2 :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Unit ↦ BoundaryRealL2.CircleL2) ()).comp
    (boundaryFourierRealEquiv (κ := Unit)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem singleSynthesis_lineFourier {scale : ℝ} (hscale : 0 < scale) (v : LineL2) :
    singleSynthesis (lineFourier hscale v) = periodize hscale v := by
  change ((boundaryFourierRealEquiv (κ := Unit)).symm (lineFourier hscale v)) () = _
  rw [synthesis_lineFourier]
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- The actual physical-piece trace is compact on the full weak space. -/
theorem exists_compact_piece_operator (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)),
      IsCompactOperator T ∧
      ∀ x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        (T x : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)]
          (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) := by
  obtain ⟨R, hR, hstrip⟩ := exists_common_strip e μ (C.centres P.chartIndex) hrho hpos
    P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
    P.support_interior P.modelPoint_mem_frontier (δ := δ)
  have hK := isCompact_coordinate_image e P.modelPoint (C.centres P.chartIndex)
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let scale := (max R B + 1) / Real.pi
  have hsc : scale * Real.pi = max R B + 1 := div_mul_cancel₀ _ Real.pi_ne_zero
  have hscale : 0 < scale := div_pos (by linarith [le_max_left R B]) Real.pi_pos
  have hfit : R < scale * Real.pi := by rw [hsc]; linarith [le_max_left R B]
  have hwindow : boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' coreBoundary e C P ⊆
      Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hb : |t| ≤ B := by simpa only [Real.norm_eq_abs] using hbound t ht
    have hp := abs_le.mp hb
    simp only [mem_Ioc, neg_mul, hsc]
    constructor <;> linarith [le_max_right R B]
  have hcompact := compact_fourier_trace_of_strip e μ (C.centres P.chartIndex) hrho hpos
    P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
    P.support_interior P.modelPoint_mem_frontier hstrip hfit hscale
  obtain ⟨A, _, _, _, hA⟩ := exists_circleToPiece e C g hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
    (fun _ hp ↦ hp.2) hscale hwindow
  let Q := singleSynthesis.comp ((lineFourier hscale).comp (patchTrace (δ := δ) e μ C hrho hpos P))
  refine ⟨A.comp Q, (hcompact.clm_comp singleSynthesis).clm_comp A, fun x ↦ ?_⟩
  apply hA (Q x)
  change (singleSynthesis (lineFourier hscale (patchTrace e μ C hrho hpos P x)) :
    AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure] _
  rw [singleSynthesis_lineFourier]
  exact periodize_coe_ae hscale _ .rfl

/-- Any bounded operator with the original physical-piece reading is the
same constructed compact operator. Compactness does not depend on its choice. -/
theorem isCompact_piece_operator (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)))
    (hT : ∀ x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (T x : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)]
        (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
          boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) : IsCompactOperator T := by
  obtain ⟨A, hA, hread⟩ := exists_compact_piece_operator e μ C g hrho hpos hboundary P (δ := δ)
  have he : T = A := by
    apply ContinuousLinearMap.ext
    intro x
    exact Lp.ext ((hT x).trans (hread x).symm)
  exact he ▸ hA

end SteklovLean.RiemannianWeakW12CompactPieces

/-- info: 'SteklovLean.RiemannianWeakW12CompactPieces.exists_compact_piece_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactPieces.exists_compact_piece_operator

/-- info: 'SteklovLean.RiemannianWeakW12CompactPieces.isCompact_piece_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactPieces.isCompact_piece_operator
