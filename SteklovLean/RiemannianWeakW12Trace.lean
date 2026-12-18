module

public import SteklovLean.WeakW12LocalTraceClassical
public import SteklovLean.FullChartSmoothBoundaryScalar
public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.FiniteL2Gluing
public import SteklovLean.WeakW12GlobalTrace

@[expose] public section

/-! # Intrinsic readings of the existing local weak W12 traces

Reuse the existing local weak traces and transport them to the intrinsic
boundary length constructed from `g`. The physical reading for every C¹
representative is proved on each actual boundary piece. Compactness and
global gluing are handled by the following modules.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianWeakW12Trace
open WeakW12Carrier WeakW12LocalBoundaryTrace WeakW12LocalTraceClassical
open FullChartAffineWeakJet BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryTransition FullChartBoundaryParameter RiemannianBoundaryLengthMeasure
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryPieceL2
open RiemannianPhysicalBoundaryMeasure
open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary
  coreBoundary_subset_source iUnion_coreBoundary)
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)
open WeakW12GlobalTrace (patchTrace)
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakTraceOperator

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

/-- The patch trace reads every C1 representative of the original scalar
class literally on its physical core, with the actual physical measure. -/
theorem patchTrace_classical (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ)
    (hx : (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (patchTrace e μ C hrho hpos P (SeparationQuotient.mk u) : ℝ → ℝ) ∘
      boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
        =ᵐ[(boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)] f := by
  have hline := trace_eq_classical e μ (C.centres P.chartIndex) hrho hpos
    P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
    P.support_range P.support_interior P.modelPoint_mem_frontier u f hx P.compact_cutoff hf
  apply (ae_physicalPoint_iff e C g hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_coreBoundary e C P)
      (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2) _).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hK := isCompact_coordinate_image e P.modelPoint (C.centres P.chartIndex)
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
  filter_upwards [ae_restrict_of_ae hline, ae_restrict_mem hK.measurableSet] with t ht htK
  obtain ⟨p, hp, rfl⟩ := htK
  dsimp only [Function.comp_apply]
  rw [physicalPoint_boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (coreBoundary_subset_source e C P hp) hp.2]
  exact ht.trans (FullChartSmoothBoundaryScalar.scalar_on_core e C P f hp.1 hp.2)

/-- One bounded operator transfers each patch trace into actual physical L2;
its literal patch reading is valid for every original weak scalar class. -/
theorem exists_piece_operator (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)),
      ∀ x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        (T x : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)]
          (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) := by
  obtain ⟨R, _, _, _, hread⟩ := exists_lineToPiece e C g hboundary
    P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2)
  exact ⟨R.comp (patchTrace e μ C hrho hpos P), fun x ↦ hread _ _ .rfl⟩
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)] in
/-- Continuous fields are in L² of the actual compact boundary length. -/
theorem continuous_memLp {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 (boundaryMeasure e C g hboundary) := by
  let := (boundaryMeasure_spec e C g hboundary).1
  have hB : ∀ᵐ p ∂(boundaryMeasure e C g hboundary),
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C g hboundary).2.1]
    exact ae_restrict_mem hboundary.measurableSet
  obtain ⟨K, hK⟩ := (hboundary.image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable K
    (hB.mono (fun p hp ↦ hK _ (mem_image_of_mem f hp)))

end SteklovLean.RiemannianWeakW12Trace

/-- info: 'SteklovLean.RiemannianWeakW12Trace.patchTrace_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12Trace.patchTrace_classical

/-- info: 'SteklovLean.RiemannianWeakW12Trace.exists_piece_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12Trace.exists_piece_operator
