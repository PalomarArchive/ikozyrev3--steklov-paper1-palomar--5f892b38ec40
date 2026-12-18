module

public import SteklovLean.RiemannianWeakW12CompactTrace
public import SteklovLean.WeakW12TraceCompatibility

@[expose] public section

/-! # Compatible intrinsic-metric traces on the full weak W¹˒² space -/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianWeakW12TraceCompatibility

open WeakW12GlobalTrace RiemannianWeakW12CompactTrace
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartFiniteBoundaryOverlap FullChartBoundaryTransition
open FullChartBoundaryParameter RiemannianGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2 FullChartGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact
    (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- Intrinsic physical readings of two weak patch traces agree on their
whole compact overlap. -/
theorem readings_compatible (P Q : Patch (I e) C)
    (x : WeakW12.Space (I e) μ (b e) rho δ) :
    ∀ᵐ p ∂(boundaryMeasure e C g hboundary).restrict
        (coreBoundary e C P ∩ coreBoundary e C Q),
      (patchTrace e μ C hrho hpos P x : ℝ → ℝ)
          (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
        (patchTrace e μ C hrho hpos Q x : ℝ → ℝ)
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) := by
  have hset : coreBoundary e C P ∩ coreBoundary e C Q =
      physicalOverlap e C P Q := by
    ext p
    simp only [coreBoundary, physicalOverlap, mem_inter_iff]
    tauto
  rw [hset]
  have hSc : physicalOverlap e C P Q ⊆
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source :=
    fun _ hp ↦ coreBoundary_subset_source e C P ⟨hp.1.1, hp.2⟩
  apply (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
    e C g hboundary P.modelPoint (C.centres P.chartIndex)
      P.modelPoint_mem_frontier (isCompact_physicalOverlap e C P Q)
      hSc (fun _ hp ↦ hp.2) _).mpr
  have hlen : RiemannianBoundaryLengthMeasure.lengthMeasure
      e P.modelPoint (C.centres P.chartIndex) g (parameters e C P Q) ≪
        volume.restrict (parameters e C P Q) :=
    withDensity_absolutelyContinuous _ _
  have ht := hlen.ae_le
    (WeakW12TraceCompatibility.patchTrace_change_on_overlap
      e μ C hrho hpos P Q x)
  have hmem := hlen.ae_le
    (ae_restrict_mem (isCompact_parameters e C P Q).measurableSet)
  filter_upwards [ht, hmem] with t ht hmem
  have hD := (parameters_subset_overlap e C P Q hmem).1
  simpa only [comp_apply,
    boundaryCoordinate_physicalPoint e P.modelPoint
      (C.centres P.chartIndex) hD, transition] using ht

/-- The intrinsic physical-piece operators agree on patch overlaps. -/
theorem pieceTrace_compatible (P Q : Patch (I e) C)
    (x : WeakW12.Space (I e) μ (b e) rho δ) :
    (pieceTrace e μ C g hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C g hboundary).restrict
        (coreBoundary e C P ∩ coreBoundary e C Q)]
      (pieceTrace e μ C g hrho hpos hboundary Q x : M → ℝ) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (pieceTrace_read e μ C g hrho hpos hboundary P x),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (pieceTrace_read e μ C g hrho hpos hboundary Q x),
    readings_compatible e μ C g hrho hpos hboundary P Q x]
      with p hp hq hc
  exact hp.trans (hc.trans hq.symm)

/-- A finite intrinsic gluing reads each of its defining pieces. -/
theorem globalTrace_reads_piece {r : ℕ} (P : Fin r → Patch (I e) C)
    (i : Fin r) (x : WeakW12.Space (I e) μ (b e) rho δ) :
    (globalTrace e μ C g hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C g hboundary).restrict (coreBoundary e C (P i))]
        (patchTrace e μ C hrho hpos (P i) x : ℝ → ℝ) ∘
          boundaryCoordinate e (P i).modelPoint
            (C.centres (P i).chartIndex) :=
  (FiniteL2Gluing.glue_coe_ae (boundaryMeasure e C g hboundary)
    (fun j ↦ coreBoundary e C (P j))
    (fun j ↦ (isCompact_coreBoundary e C (P j)).measurableSet)
    (fun j ↦ pieceTrace e μ C g hrho hpos hboundary (P j) x)
    (fun j k ↦ pieceTrace_compatible
      e μ C g hrho hpos hboundary (P j) (P k) x) i).trans
        (pieceTrace_read e μ C g hrho hpos hboundary (P i) x)

/-- A covering intrinsic gluing reads every geometric patch. -/
theorem globalTrace_reads_patch {r : ℕ} (P : Fin r → Patch (I e) C)
    (hcover : ∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region)
    (Q : Patch (I e) C) (x : WeakW12.Space (I e) μ (b e) rho δ) :
    (globalTrace e μ C g hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C g hboundary).restrict (coreBoundary e C Q)]
        (patchTrace e μ C hrho hpos Q x : ℝ → ℝ) ∘
          boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) := by
  have hset : (⋃ i, coreBoundary e C (P i) ∩ coreBoundary e C Q) =
      coreBoundary e C Q := by
    rw [← iUnion_inter, iUnion_coreBoundary e C P hcover]
    exact inter_eq_right.mpr (fun _ hp ↦ hp.2)
  rw [← hset]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (globalTrace_reads_piece e μ C g hrho hpos hboundary P i x),
    readings_compatible e μ C g hrho hpos hboundary (P i) Q x]
      with p hp hc
  exact hp.trans hc

/-- Literal intrinsic physical readings in every patch. -/
def Reads (T : WeakW12.Space (I e) μ (b e) rho δ →L[ℝ]
    BoundaryL2 e C g hboundary) : Prop :=
  ∀ (P : Patch (I e) C) (x : WeakW12.Space (I e) μ (b e) rho δ),
    (T x : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
      (coreBoundary e C P)]
        (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
          boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)

/-- Patch readings determine the intrinsic global operator uniquely. -/
theorem unique_of_reads
    (V W : WeakW12.Space (I e) μ (b e) rho δ →L[ℝ]
      BoundaryL2 e C g hboundary)
    (hV : Reads e μ C g hrho hpos hboundary V)
    (hW : Reads e μ C g hrho hpos hboundary W) : V = W := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover (I e) C hboundary
  apply ContinuousLinearMap.ext
  intro x
  apply FiniteL2Gluing.unique (boundaryMeasure e C g hboundary)
    (fun i ↦ coreBoundary e C (P i))
  · rw [iUnion_coreBoundary e C P hcover]
    exact (boundaryMeasure_spec e C g hboundary).2.1
  · intro i
    exact (hV (P i) x).trans (hW (P i) x).symm

/-- Every compatible intrinsic trace reads classical representatives
literally on the whole boundary. -/
theorem classical_of_reads
    (T : WeakW12.Space (I e) μ (b e) rho δ →L[ℝ]
      BoundaryL2 e C g hboundary)
    (hT : Reads e μ C g hrho hpos hboundary T)
    (u : WeakW12Carrier.Carrier (I e) μ (b e) rho δ) (f : M → ℝ)
    (hx : (WeakW12Carrier.raw (I e) μ (b e) u).1 =ᵐ[
      MS.mu0 (I e) μ (b e) rho δ] f)
    (hf : ContMDiff (I e) 𝓘(ℝ, ℝ) 1 f) :
    (T (SeparationQuotient.mk u) : M → ℝ) =ᵐ[
      boundaryMeasure e C g hboundary] f := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover (I e) C hboundary
  have he := unique_of_reads e μ C g hrho hpos hboundary T
    (globalTrace e μ C g hrho hpos hboundary P) hT
    (globalTrace_reads_patch e μ C g hrho hpos hboundary P hcover)
  rw [he]
  exact globalTrace_classical e μ C g hrho hpos hboundary
    P hcover u f hx hf

/-- The intrinsic metric has one compact global weak trace with all patch
readings. -/
theorem exists_unique_compact_trace :
    ∃! T : WeakW12.Space (I e) μ (b e) rho δ →L[ℝ]
      BoundaryL2 e C g hboundary,
      IsCompactOperator T ∧ Reads e μ C g hrho hpos hboundary T := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover (I e) C hboundary
  refine ⟨globalTrace e μ C g hrho hpos hboundary P,
    ⟨isCompact_globalTrace e μ C g hrho hpos hboundary P,
      globalTrace_reads_patch e μ C g hrho hpos hboundary P hcover⟩, ?_⟩
  intro T hT
  exact unique_of_reads e μ C g hrho hpos hboundary _ _ hT.2
    (globalTrace_reads_patch e μ C g hrho hpos hboundary P hcover)

end SteklovLean.RiemannianWeakW12TraceCompatibility

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianWeakW12TraceCompatibility.readings_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12TraceCompatibility.readings_compatible

/-- info: 'SteklovLean.RiemannianWeakW12TraceCompatibility.globalTrace_reads_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12TraceCompatibility.globalTrace_reads_patch

/-- info: 'SteklovLean.RiemannianWeakW12TraceCompatibility.classical_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12TraceCompatibility.classical_of_reads

/-- info: 'SteklovLean.RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace
