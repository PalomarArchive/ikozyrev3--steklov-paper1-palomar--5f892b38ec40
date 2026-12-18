module

public import SteklovLean.WeakW12BoundaryTraceTransition
public import SteklovLean.WeakW12GlobalCompactTrace
public import SteklovLean.FullChartFiniteBoundaryOverlap

@[expose] public section

/-! # Compatible physical traces on the entire weak W¹,² space
Local scalar compatibility propagates to whole compact overlaps and the true
boundary length measure. Every finite gluing reads every patch for all weak
inputs. These readings determine one compact global operator.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12TraceCompatibility
open WeakW12GlobalTrace WeakW12GlobalCompactTrace WeakW12BoundaryTraceTransition
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartFiniteBoundaryOverlap FullChartBoundaryTransition FullChartBoundaryParameter
open FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2 FullChartBoundaryLengthMeasure
open ImmersionCoordinates

private theorem ae_on_compact_of_local {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) {K : Set A} (hK : IsCompact K) (p : A → Prop)
    (h : ∀ t ∈ K, ∃ U : Set A, U ∈ 𝓝 t ∧ ∀ᵐ s ∂μ.restrict U, p s) :
    ∀ᵐ s ∂μ.restrict K, p s := by
  classical
  choose U hU hlocal using fun t : K ↦ h t t.property
  have hcover : K ⊆ ⋃ t : K, interior (U t) := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨t, ht⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun t : K ↦ interior (U t))
    (fun _ ↦ isOpen_interior) hcover
  apply ae_restrict_of_ae_restrict_of_subset hs
  apply (ae_restrict_biUnion_finset_iff _ s p).mpr
  intro t _
  exact ae_restrict_of_ae_restrict_of_subset interior_subset (hlocal t)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- The original patch traces agree on the entire compact parameter overlap
for every full weak scalar class. -/
theorem patchTrace_change_on_overlap (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ∀ᵐ t ∂volume.restrict (parameters e C P Q),
      (patchTrace e μ C hrho hpos P x : ℝ → ℝ) t =
        (patchTrace e μ C hrho hpos Q x : ℝ → ℝ)
          (transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) t) := by
  apply ae_on_compact_of_local volume (isCompact_parameters e C P Q)
  intro t ht
  obtain ⟨hPone, hQone⟩ := cutoffs_one_on_parameters e C P Q ht
  obtain ⟨U, _, htU, _, H⟩ := coordinate_trace_change_chart e μ (C.centres P.chartIndex)
    (C.centres Q.chartIndex) hrho hpos P.compact_buffer Q.compact_buffer
    P.buffer_subset_target Q.buffer_subset_target P.cutoff Q.cutoff P.smooth_cutoff Q.smooth_cutoff
    P.modelPoint Q.modelPoint P.support_interior Q.support_interior P.modelPoint_mem_frontier
    Q.modelPoint_mem_frontier (parameters_subset_overlap e C P Q ht) hPone hQone
  exact ⟨U, htU, H x⟩

/-- Compatibility is in the true physical boundary measure, not only the
coordinate line measure. -/
theorem readings_compatible (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ∀ᵐ p ∂(boundaryMeasure e C F hboundary).restrict (coreBoundary e C P ∩ coreBoundary e C Q),
      (patchTrace e μ C hrho hpos P x : ℝ → ℝ)
          (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
        (patchTrace e μ C hrho hpos Q x : ℝ → ℝ)
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) := by
  have hset : coreBoundary e C P ∩ coreBoundary e C Q = physicalOverlap e C P Q := by
    ext p
    simp only [coreBoundary, physicalOverlap, mem_inter_iff]
    tauto
  rw [hset]
  have hSc : physicalOverlap e C P Q ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source :=
    fun _ hp ↦ coreBoundary_subset_source e C P ⟨hp.1.1, hp.2⟩
  apply (ae_physicalPoint_iff e C F hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_physicalOverlap e C P Q) hSc (fun _ hp ↦ hp.2) _).mpr
  have hlen : lengthMeasure e P.modelPoint (C.centres P.chartIndex) F (parameters e C P Q) ≪
      volume.restrict (parameters e C P Q) := withDensity_absolutelyContinuous _ _
  have ht := hlen.ae_le (patchTrace_change_on_overlap e μ C hrho hpos P Q x)
  have hmem := hlen.ae_le (ae_restrict_mem (isCompact_parameters e C P Q).measurableSet)
  filter_upwards [ht, hmem] with t ht hmem
  have hD := (parameters_subset_overlap e C P Q hmem).1
  simpa only [comp_apply, boundaryCoordinate_physicalPoint e P.modelPoint (C.centres P.chartIndex) hD,
    transition] using ht

/-- The original chosen physical-piece operators themselves agree on overlaps. -/
theorem pieceTrace_compatible (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (pieceTrace e μ C F hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C F hboundary).restrict (coreBoundary e C P ∩ coreBoundary e C Q)]
        (pieceTrace e μ C F hrho hpos hboundary Q x : M → ℝ) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show coreBoundary e C P ∩ coreBoundary e C Q ⊆ coreBoundary e C P from inter_subset_left)
    (pieceTrace_read e μ C F hrho hpos hboundary P x),
    ae_restrict_of_ae_restrict_of_subset
      (show coreBoundary e C P ∩ coreBoundary e C Q ⊆ coreBoundary e C Q from inter_subset_right)
      (pieceTrace_read e μ C F hrho hpos hboundary Q x),
    readings_compatible e μ C F hrho hpos hboundary P Q x] with p hp hq hc
  exact hp.trans (hc.trans hq.symm)

/-- Every finite gluing reads each of its original physical pieces on every weak input. -/
theorem globalTrace_reads_piece {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (i : Fin r) (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (globalTrace e μ C F hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C F hboundary).restrict (coreBoundary e C (P i))]
        (patchTrace e μ C hrho hpos (P i) x : ℝ → ℝ) ∘
          boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) :=
  (FiniteL2Gluing.glue_coe_ae (boundaryMeasure e C F hboundary) (fun j ↦ coreBoundary e C (P j))
    (fun j ↦ (isCompact_coreBoundary e C (P j)).measurableSet)
    (fun j ↦ pieceTrace e μ C F hrho hpos hboundary (P j) x)
    (fun j k ↦ pieceTrace_compatible e μ C F hrho hpos hboundary (P j) (P k) x) i).trans
      (pieceTrace_read e μ C F hrho hpos hboundary (P i) x)

/-- A covering gluing reads every geometric patch, including patches outside
the chosen finite family, for all nonsmooth full weak inputs. -/
theorem globalTrace_reads_patch {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (hcover : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region)
    (Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (globalTrace e μ C F hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C F hboundary).restrict (coreBoundary e C Q)]
        (patchTrace e μ C hrho hpos Q x : ℝ → ℝ) ∘
          boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) := by
  have hset : (⋃ i, coreBoundary e C (P i) ∩ coreBoundary e C Q) = coreBoundary e C Q := by
    rw [← iUnion_inter, iUnion_coreBoundary e C P hcover]
    exact inter_eq_right.mpr (fun _ hp ↦ hp.2)
  rw [← hset]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (globalTrace_reads_piece e μ C F hrho hpos hboundary P i x),
    readings_compatible e μ C F hrho hpos hboundary (P i) Q x] with p hp hc
  exact hp.trans hc

/-- Literal physical readings in every patch for the full weak source. -/
def Reads (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
    BoundaryL2 e C F hboundary) : Prop :=
  ∀ (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ),
    (T x : M → ℝ) =ᵐ[(boundaryMeasure e C F hboundary).restrict (coreBoundary e C P)]
      (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
        boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)

/-- All actual patch readings determine the global operator uniquely,
without appealing to global smooth density. -/
theorem unique_of_reads
    (V W : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary)
    (hV : Reads e μ C F hrho hpos hboundary V) (hW : Reads e μ C F hrho hpos hboundary W) : V = W := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  apply ContinuousLinearMap.ext
  intro x
  apply FiniteL2Gluing.unique (boundaryMeasure e C F hboundary) (fun i ↦ coreBoundary e C (P i))
  · rw [iUnion_coreBoundary e C P hcover]
    exact (boundaryMeasure_spec e C F hboundary).2.1
  · intro i
    exact (hV (P i) x).trans (hW (P i) x).symm

/-- The uniquely determined physical reading has the original C¹ boundary
value, on the same operator that is used in the compact construction. -/
theorem classical_of_reads
    (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary) (hT : Reads e μ C F hrho hpos hboundary T)
    (u : WeakW12Carrier.Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    (f : M → ℝ)
    (hx : (WeakW12Carrier.raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[
      MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (T (SeparationQuotient.mk u) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary] f := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  have he := unique_of_reads e μ C F hrho hpos hboundary T
    (globalTrace e μ C F hrho hpos hboundary P) hT
    (globalTrace_reads_patch e μ C F hrho hpos hboundary P hcover)
  rw [he]
  exact globalTrace_classical e μ C F hrho hpos hboundary P hcover u f hx hf

/-- The original compact global operator is independent of the chosen
finite patch cover and of its enumeration/disjoint measurable refinement. -/
theorem globalTrace_independent_cover {r s : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Fin s → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (hP : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region)
    (hQ : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (Q i).region) :
    globalTrace (δ := δ) e μ C F hrho hpos hboundary P =
      globalTrace e μ C F hrho hpos hboundary Q :=
  unique_of_reads e μ C F hrho hpos hboundary _ _
    (globalTrace_reads_patch e μ C F hrho hpos hboundary P hP)
    (globalTrace_reads_patch e μ C F hrho hpos hboundary Q hQ)

/-- There is one compact bounded trace with every original physical patch
reading on the whole weak space. Both compactness and the readings are derived. -/
theorem exists_unique_compact_trace :
    ∃! T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary,
      IsCompactOperator T ∧ Reads e μ C F hrho hpos hboundary T := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  refine ⟨globalTrace e μ C F hrho hpos hboundary P,
    ⟨isCompact_globalTrace e μ C F hrho hpos hboundary P,
      globalTrace_reads_patch e μ C F hrho hpos hboundary P hcover⟩, ?_⟩
  intro T hT
  exact unique_of_reads e μ C F hrho hpos hboundary _ _ hT.2
    (globalTrace_reads_patch e μ C F hrho hpos hboundary P hcover)

end SteklovLean.WeakW12TraceCompatibility

/-- info: 'SteklovLean.WeakW12TraceCompatibility.patchTrace_change_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.patchTrace_change_on_overlap

/-- info: 'SteklovLean.WeakW12TraceCompatibility.readings_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.readings_compatible

/-- info: 'SteklovLean.WeakW12TraceCompatibility.pieceTrace_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.pieceTrace_compatible

/-- info: 'SteklovLean.WeakW12TraceCompatibility.globalTrace_reads_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.globalTrace_reads_piece

/-- info: 'SteklovLean.WeakW12TraceCompatibility.globalTrace_reads_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.globalTrace_reads_patch

/-- info: 'SteklovLean.WeakW12TraceCompatibility.Reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.Reads

/-- info: 'SteklovLean.WeakW12TraceCompatibility.unique_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.unique_of_reads

/-- info: 'SteklovLean.WeakW12TraceCompatibility.classical_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.classical_of_reads

/-- info: 'SteklovLean.WeakW12TraceCompatibility.globalTrace_independent_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.globalTrace_independent_cover

/-- info: 'SteklovLean.WeakW12TraceCompatibility.exists_unique_compact_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12TraceCompatibility.exists_unique_compact_trace
