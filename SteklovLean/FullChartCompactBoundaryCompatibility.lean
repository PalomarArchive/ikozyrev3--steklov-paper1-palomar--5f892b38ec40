module

public import SteklovLean.FullChartFiniteBoundaryOverlap
public import SteklovLean.FullChartConormalTraceTransition
public import SteklovLean.FullChartBoundaryJacobianCoefficients

@[expose] public section

/-!
# Original traces agree on whole compact physical overlaps

A finite subcover propagates the proved local scalar and full covector laws
to every compact overlap of the constructed patches. The induced metric
conormal then agrees both in the line parameter and in physical length measure.
No fractional scale or selected local operator is changed by this argument.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartCompactBoundaryCompatibility

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartFiniteBoundaryOverlap FullChartBoundaryTransition
open FullChartBoundaryJacobianCoefficients FullChartConormalTraceTransition
open FullChartBoundaryLengthMeasure FullChartConormalTransition FullChartMetricConormal
open FullChartBoundaryParameter BoundaryLinePeriodization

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
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

/-- The original compatible weak completion, shared with the geometric Laplacian. -/
abbrev Domain := UniformSpace.Completion
  (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
    (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)

/-- The existing actual line trace in the constructed physical patch. -/
abbrev valueTrace (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :=
  FullChartBoundaryTraceOperator.coordinateTrace e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    P.modelPoint P.support_interior P.modelPoint_mem_frontier

/-- Both existing coordinate first traces, including the normal slot. -/
abbrev firstTrace (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) (k : Fin 2) :=
  FullChartBoundaryTraceOperator.coordinateFirstTrace e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    P.modelPoint P.support_interior P.modelPoint_mem_frontier k

/-- The raw metric conormal from the same immersion and actual first traces. -/
abbrev conormalLine (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :=
  conormalLineField e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    P.modelPoint P.support_interior P.modelPoint_mem_frontier

variable (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

/-- Scalar and full covector identities hold on the entire actual compact
physical overlap for every original completed input. -/
theorem traces_change_on_overlap (x : Domain e μ C F rho δ hE) :
    ∀ᵐ t ∂volume.restrict (parameters e C P Q),
      (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ) t =
        (valueTrace e μ C F rho δ hE hrho hpos Q x : ℝ → ℝ)
          (transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) t) ∧
      ∀ i : Fin 2,
        (firstTrace e μ C F rho δ hE hrho hpos P i x : ℝ → ℝ) t =
          ∑ k : Fin 2, coefficient e P.modelPoint Q.modelPoint
            (C.centres P.chartIndex) (C.centres Q.chartIndex) i k t *
              (firstTrace e μ C F rho δ hE hrho hpos Q k x : ℝ → ℝ)
                (transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) t) := by
  apply ae_on_compact_of_local volume (isCompact_parameters e C P Q)
  intro t ht
  obtain ⟨hPone, hQone⟩ := cutoffs_one_on_parameters e C P Q ht
  obtain ⟨U, _, htU, _, H⟩ := FullChartBoundaryTraceTransition.coordinate_traces_change_chart
    e μ C F rho δ hE hrho hpos P.chartIndex Q.chartIndex P.compact_buffer Q.compact_buffer
      P.buffer_subset_target Q.buffer_subset_target P.cutoff Q.cutoff P.smooth_cutoff Q.smooth_cutoff
      P.modelPoint Q.modelPoint P.support_interior Q.support_interior
      P.modelPoint_mem_frontier Q.modelPoint_mem_frontier (parameters_subset_overlap e C P Q ht) hPone hQone
  exact ⟨U, htU, H x⟩

/-- The physical metric contracts the full covector law to a scalar conormal
identity on the whole compact overlap, in actual line measure. -/
theorem conormal_change_on_overlap (x : Domain e μ C F rho δ hE) :
    conormalLine e μ C F rho δ hE hrho hpos P x =ᵐ[volume.restrict (parameters e C P Q)]
      conormalLine e μ C F rho δ hE hrho hpos Q x ∘
        transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) := by
  filter_upwards [traces_change_on_overlap e μ C F rho δ hE hrho hpos P Q x,
    ae_restrict_mem (isCompact_parameters e C P Q).measurableSet] with t ht htP
  change (∑ i, lineCoeff e P.modelPoint (C.centres P.chartIndex) F i t *
    (firstTrace e μ C F rho δ hE hrho hpos P i x : ℝ → ℝ) t) = _
  calc
    _ = ∑ i, lineCoeff e P.modelPoint (C.centres P.chartIndex) F i t *
        (∑ k, coefficient e P.modelPoint Q.modelPoint (C.centres P.chartIndex)
          (C.centres Q.chartIndex) i k t *
            (firstTrace e μ C F rho δ hE hrho hpos Q k x : ℝ → ℝ)
              (transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex) t)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ht.2 i]
    _ = _ := conormal_reading_transition e F P.modelPoint Q.modelPoint
      (C.centres P.chartIndex) (C.centres Q.chartIndex) P.modelPoint_mem_frontier
        Q.modelPoint_mem_frontier (parameters_subset_overlap e C P Q htP) _

/-- The same conormal identity uses the actual induced length measure;
its local L² membership is also derived on the entire compact overlap. -/
theorem conormal_length_on_overlap (x : Domain e μ C F rho δ hE) :
    MemLp (conormalLine e μ C F rho δ hE hrho hpos P x) 2
      (lengthMeasure e P.modelPoint (C.centres P.chartIndex) F (parameters e C P Q)) ∧
    (conormalLine e μ C F rho δ hE hrho hpos P x =ᵐ[
      lengthMeasure e P.modelPoint (C.centres P.chartIndex) F (parameters e C P Q)]
        conormalLine e μ C F rho δ hE hrho hpos Q x ∘
          transition e P.modelPoint Q.modelPoint (C.centres P.chartIndex) (C.centres Q.chartIndex)) := by
  have hD : parameters e C P Q ⊆ parameterDomain e P.modelPoint (C.centres P.chartIndex) :=
    fun _ ht ↦ (parameters_subset_overlap e C P Q ht).1
  refine ⟨(memLp_lengthMeasure_iff e P.modelPoint (C.centres P.chartIndex) F
    P.modelPoint_mem_frontier (isCompact_parameters e C P Q) hD).mpr ?_, ?_⟩
  · exact memLp_conormalLineField_on e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint P.support_interior
      P.modelPoint_mem_frontier (isCompact_parameters e C P Q) hD x
  · exact (ae_lengthMeasure_iff e P.modelPoint (C.centres P.chartIndex) F P.modelPoint_mem_frontier
      (isCompact_parameters e C P Q).measurableSet hD _).mpr
        (conormal_change_on_overlap e μ C F rho δ hE hrho hpos P Q x)

end SteklovLean.FullChartCompactBoundaryCompatibility

section AxiomCheck

/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.Domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.Domain


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.valueTrace


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.firstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.firstTrace


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.conormalLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.conormalLine


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.traces_change_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.traces_change_on_overlap


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.conormal_change_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.conormal_change_on_overlap


/-- info: 'SteklovLean.FullChartCompactBoundaryCompatibility.conormal_length_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactBoundaryCompatibility.conormal_length_on_overlap

end AxiomCheck
