module

public import SteklovLean.RiemannianPoissonHarmonicRellichGlobal
public import SteklovLean.RiemannianBoundaryL2Localization

@[expose] public section

/-!
# Physical L² localization by a full Rellich packet cutoff

The final Rellich cutoff is supported on a compact physical boundary piece.
This file packages its literal boundary reading as a bounded map from the
physical boundary `L²` space to one normalized circle.  It is the zeroth-order
map that will later be lifted, by closed graph, to circle `H¹`.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryParameter RiemannianGlobalBoundaryMeasure
open RiemannianPoissonHarmonicRellichPatch HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The literal value cutoff of every retained Rellich packet defines a
bounded localization from physical boundary `L²` to a circle.  Its reading
uses the entire cutoff support. -/
theorem exists_packet_value_circleLocalization
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    {scale : ℝ} (hs : 0 < scale) :
    ∃ (L : BoundaryL2 e C metric hb →L[ℝ] BoundaryRealL2.CircleL2) (B : ℝ),
      0 ≤ B ∧ (∀ v, ‖L v‖ ≤ B * ‖v‖) ∧
      ∀ (v : BoundaryL2 e C metric hb) (q : M → ℝ),
        (v : M → ℝ) =ᵐ[boundaryMeasure e C metric hb] q →
        (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ Ld.localization.a
              (boundaryPoint (BoundaryLinePeriodization.parameter scale θ)) *
            q (physicalPoint e Ld.base.P.modelPoint
              (C.centres Ld.base.P.chartIndex)
              (BoundaryLinePeriodization.parameter scale θ)) := by
  have hsource : Ld.physicalBoundarySupport e ⊆
      (chartAt (EuclideanHalfSpace 2) (C.centres Ld.base.P.chartIndex)).source := by
    simpa only [extChartAt_source] using
      Ld.physicalBoundarySupport_subset_source e
  have h := RiemannianBoundaryL2Localization.exists_circleLocalization
    e C metric hb Ld.base.P.modelPoint (C.centres Ld.base.P.chartIndex)
      Ld.base.P.modelPoint_mem_frontier
      (Ld.isCompact_physicalBoundarySupport e) hsource
      (Ld.physicalBoundarySupport_subset_boundary e)
      (fun t : ℝ ↦ Ld.localization.a (boundaryPoint t))
      (Ld.contDiff_cutoffLine e).continuous
      (Ld.cutoffLine_support_subset_coordinateImage e) hs
  exact h

end SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2.exists_packet_value_circleLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2.exists_packet_value_circleLocalization
