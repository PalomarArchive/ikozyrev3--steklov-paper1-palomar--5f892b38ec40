module

public import SteklovLean.FullChartBoundaryPlateau
public import SteklovLean.FullChartBoundaryLineLocalization
public import SteklovLean.FullChartFiniteBoundaryOverlap
public import SteklovLean.FullChartGlobalBoundaryMeasure

@[expose] public section

/-!
# Overlap coefficients for an arbitrary target line cutoff

The standard physical Sobolev change matrix uses a target partition weight.
Rellich packets instead carry a prescribed smooth compact line cutoff.  This
file proves that multiplying it by a source plateau is again a globally smooth
compact coefficient supported in the genuine compact chart overlap.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundaryCutoffOverlapWeights

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLineLocalization FullChartGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  {r : ℕ} (P' : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P'}
  (R : Plateau Q') (ψ : ℝ → ℝ)

/-- A target line cutoff times one source plateau, both read in the target
boundary parameter. -/
def coefficient (j : Fin r) (t : ℝ) : ℝ :=
  ψ t * lineWeight e P.modelPoint (C.centres P.chartIndex) (R.cutoff j) t

include P ψ in
/-- The assumed physical target support lies in the valid target parameter
domain. -/
theorem support_cutoff_subset_domain
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' coreBoundary e C P) :
    tsupport ψ ⊆ parameterDomain e P.modelPoint (C.centres P.chartIndex) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := hψK ht
  exact boundaryCoordinate_mem_domain e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier
    (by simpa only [extChartAt_source] using P.core_subset_source hp.1) hp.2

include P R ψ in
/-- The arbitrary target cutoff removes all invalid inverse-chart readings,
so the overlap coefficient is smooth even though the source plateau need not
be supported in the target chart by itself. -/
theorem smooth_coefficient (hψ : ContDiff ℝ ∞ ψ)
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' coreBoundary e C P) (j : Fin r) :
    ContDiff ℝ ∞ (coefficient e C P P' R ψ j) := by
  have hψD := support_cutoff_subset_domain e C P ψ hψK
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ parameterDomain e P.modelPoint (C.centres P.chartIndex)
  · have hphysical := ((R.cutoff j).contMDiff.contMDiffAt.comp t
      (contMDiffAt_physicalPoint_smooth e P.modelPoint
        (C.centres P.chartIndex) P.modelPoint_mem_frontier ht)).contDiffAt
    have hlocal : lineWeight e P.modelPoint (C.centres P.chartIndex)
        (R.cutoff j) =ᶠ[𝓝 t]
          (R.cutoff j) ∘ physicalPoint e P.modelPoint
            (C.centres P.chartIndex) := by
      filter_upwards [(isOpen_parameterDomain e P.modelPoint
        (C.centres P.chartIndex) P.modelPoint_mem_frontier).mem_nhds ht] with u hu
      exact lineWeight_apply e P.modelPoint (C.centres P.chartIndex)
        (R.cutoff j) hu
    apply (hψ.contDiffAt.mul hphysical).congr_of_eventuallyEq
    filter_upwards [hlocal] with u hu
    simp only [coefficient, Function.comp_apply, hu]
  · have htψ : t ∉ tsupport ψ := fun H ↦ ht (hψD H)
    have hzero : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp htψ
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with u hu
    simp only [coefficient, hu, Pi.zero_apply, zero_mul]

include P R ψ in
/-- The coefficient is supported in the actual compact overlap of the target
patch and the chosen source patch. -/
theorem support_coefficient
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' coreBoundary e C P) (j : Fin r) :
    tsupport (coefficient e C P P' R ψ j) ⊆ parameters e C P (P' j) := by
  intro t ht
  have htψ : t ∈ tsupport ψ := tsupport_mul_subset_left ht
  obtain ⟨p, hp, rfl⟩ := hψK htψ
  have hsource : p ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using P.core_subset_source hp.1
  have htD := boundaryCoordinate_mem_domain e P.modelPoint
    (C.centres P.chartIndex) P.modelPoint_mem_frontier hsource hp.2
  have htline : boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p ∈
      tsupport (lineWeight e P.modelPoint (C.centres P.chartIndex) (R.cutoff j)) :=
    tsupport_mul_subset_right ht
  have hpR : p ∈ tsupport (R.cutoff j) := by
    by_contra hnot
    have hz : R.cutoff j =ᶠ[𝓝 p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcont := (contMDiffAt_physicalPoint_smooth e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier htD).continuousAt
    have he : physicalPoint e P.modelPoint (C.centres P.chartIndex)
        (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) = p :=
      physicalPoint_boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
        P.modelPoint_mem_frontier hsource hp.2
    have hz' : R.cutoff j =ᶠ[𝓝 (physicalPoint e P.modelPoint
        (C.centres P.chartIndex)
          (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p))] 0 := by
      rwa [he]
    have hcomp := hz'.comp_tendsto hcont
    have hdom := (isOpen_parameterDomain e P.modelPoint
      (C.centres P.chartIndex) P.modelPoint_mem_frontier).mem_nhds htD
    have hlinezero : lineWeight e P.modelPoint (C.centres P.chartIndex)
        (R.cutoff j) =ᶠ[𝓝 (boundaryCoordinate e P.modelPoint
          (C.centres P.chartIndex) p)] 0 := by
      filter_upwards [hcomp, hdom] with u hu hDu
      rw [lineWeight_apply e P.modelPoint (C.centres P.chartIndex)
        (R.cutoff j) hDu]
      simpa only [Function.comp_apply, Pi.zero_apply] using hu
    exact (notMem_tsupport_iff_eventuallyEq.mpr hlinezero) htline
  exact ⟨p, ⟨⟨hp.1, (P' j).region_subset_core (R.support_region j hpR)⟩,
    hp.2⟩, rfl⟩

include P ψ in
/-- Compactness comes from the prescribed compact target support. -/
theorem compact_coefficient (hψc : HasCompactSupport ψ) (j : Fin r) :
    HasCompactSupport (coefficient e C P P' R ψ j) := hψc.mul_right

include P R ψ in
/-- The zero-extended coefficient reads the literal target cutoff times the
source plateau at every parameter, including outside the target domain. -/
theorem coefficient_reading
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' coreBoundary e C P)
    (j : Fin r) (t : ℝ) :
    coefficient e C P P' R ψ j t = ψ t *
      R.cutoff j (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) := by
  by_cases ht : t ∈ parameterDomain e P.modelPoint (C.centres P.chartIndex)
  · rw [coefficient, lineWeight_apply e P.modelPoint
      (C.centres P.chartIndex) (R.cutoff j) ht]
  · have hψD := support_cutoff_subset_domain e C P ψ hψK
    have hz : ψ t = 0 := notMem_support.mp
      (fun h ↦ ht (hψD (subset_tsupport ψ h)))
    simp only [coefficient, lineWeight, indicator_of_notMem ht, hz, zero_mul]

include P R ψ in
/-- Inserting the source plateau does not change its own partition summand. -/
theorem coefficient_mul_source_weight
    (hψK : tsupport ψ ⊆ boundaryCoordinate e P.modelPoint
      (C.centres P.chartIndex) '' coreBoundary e C P)
    (j : Fin r) (t : ℝ) :
    coefficient e C P P' R ψ j t *
        Q'.weights j (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) =
      ψ t * Q'.weights j
        (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) := by
  rw [coefficient_reading e C P P' R ψ hψK, mul_assoc, R.mul_weight]

end SteklovLean.FullChartBoundaryCutoffOverlapWeights

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryCutoffOverlapWeights.smooth_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffOverlapWeights.smooth_coefficient

/-- info: 'SteklovLean.FullChartBoundaryCutoffOverlapWeights.support_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffOverlapWeights.support_coefficient

/-- info: 'SteklovLean.FullChartBoundaryCutoffOverlapWeights.coefficient_mul_source_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffOverlapWeights.coefficient_mul_source_weight

end AxiomCheck
