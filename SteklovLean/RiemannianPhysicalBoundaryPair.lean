module

public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.FullChartBoundaryBuffer
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-!
# Supported intrinsic boundary pairings in a chart parameter

An intrinsic physical `L²` field with a known reading on a compact boundary
core pairs with a continuous core-supported test exactly as its parameter
reading against the metric length measure on the original chart buffer.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalBoundaryPair

open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartGlobalBoundaryMeasure FullChartBoundaryParameter
open FullChartBoundaryTransition FullChartBoundaryBuffer
open RiemannianBoundaryLengthMeasure RiemannianPhysicalBoundaryMeasure
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryPieceL2
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact
    (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "z" => P.modelPoint
local notation "c" => C.centres P.chartIndex
local notation "ν" => boundaryMeasure e C g hboundary
local notation "B" => coreBoundary e C P
local notation "K" => boundaryCoordinate e z c '' B
local notation "S" => boundaryParameters e z P.buffer

/-- Exact intrinsic change of variables for a physical `L²` field paired
with a continuous physical test supported in the patch core. -/
theorem integral_pair_eq_buffer
    (v : BoundaryL2 e C g hboundary) (n : ℝ → ℝ)
    (hv : (v : M → ℝ) =ᵐ[(ν).restrict B]
      n ∘ boundaryCoordinate e z c)
    {f : M → ℝ} (hf : Continuous f) (hfS : tsupport f ⊆ P.core) :
    Integrable (fun p ↦ v p * f p) ν ∧
      (∫ p, v p * f p ∂ν) =
        ∫ t, n t * f (physicalPoint e z c t)
          ∂lengthMeasure e z c g S := by
  let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hboundary).1
  have hfc : HasCompactSupport f :=
    P.compact_core.of_isClosed_subset (isClosed_tsupport f) hfS
  have hfm : MemLp f 2 ν := hf.memLp_of_hasCompactSupport hfc
  have hi : Integrable (fun p ↦ v p * f p) ν :=
    (Lp.memLp v).integrable_mul hfm
  refine ⟨hi, ?_⟩
  have hB := isCompact_coreBoundary e C P
  have hBc := coreBoundary_subset_source e C P
  have hBb : B ⊆ (I).boundary M := inter_subset_right
  have hK := isCompact_coordinate_image e z c hB hBc
  have hKD : K ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c P.modelPoint_mem_frontier
      (hBc hp) hp.2
  have hSD := boundaryParameters_subset_domain e z c P.buffer_subset_target
  have hKS : K ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    have hd := boundaryCoordinate_mem_domain e z c
      P.modelPoint_mem_frontier (hBc hp) hp.2
    change linePoint e z (boundaryCoordinate e z c p) ∈ P.buffer
    rw [← physicalPoint_coordinates e z c hd,
      physicalPoint_boundaryCoordinate e z c P.modelPoint_mem_frontier
        (hBc hp) hp.2]
    exact P.model_image_core_subset_buffer ⟨p, hp.1, rfl⟩
  have hg : AEMeasurable (physicalPoint e z c)
      (lengthMeasure e z c g K) :=
    ((show ContinuousOn (physicalPoint e z c) K from fun _ ht ↦
      (contMDiffAt_physicalPoint_smooth e z c P.modelPoint_mem_frontier
        (hKD ht)).continuousAt.continuousWithinAt).aemeasurable
          hK.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : Measure.map (physicalPoint e z c)
      (lengthMeasure e z c g K) = (ν).restrict B := by
    rw [← restrict_piece e z c g P.modelPoint_mem_frontier
      hB.measurableSet hBc hBb,
      ← (boundaryMeasure_spec e C g hboundary).2.2 c z
        P.modelPoint_mem_frontier,
      Measure.restrict_restrict_of_subset hBc]
  have hread := (ae_physicalPoint_iff e C g hboundary z c
    P.modelPoint_mem_frontier hB hBc hBb
      (fun p ↦ v p = n (boundaryCoordinate e z c p))).mp hv
  have hparam : (fun t ↦ v (physicalPoint e z c t) *
      f (physicalPoint e z c t)) =ᵐ[lengthMeasure e z c g K]
      (fun t ↦ n t * f (physicalPoint e z c t)) := by
    have hk : ∀ᵐ t ∂lengthMeasure e z c g K, t ∈ K :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hK.measurableSet)
    filter_upwards [hread, hk] with t ht htK
    rw [ht, boundaryCoordinate_physicalPoint e z c (hKD htK)]
  have hzero : ∀ᵐ p ∂ν, p ∉ B → v p * f p = 0 := by
    have hb : ∀ᵐ p ∂ν, p ∈ (I).boundary M := by
      rw [← (boundaryMeasure_spec e C g hboundary).2.1]
      exact ae_restrict_mem
        ((I).isClosed_boundary (n := ∞) (by simp)).measurableSet
    filter_upwards [hb] with p hp hpn
    have hn : p ∉ tsupport f := fun hs ↦ hpn ⟨hfS hs, hp⟩
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hzeroK : ∀ t ∈ S \ K,
      n t * f (physicalPoint e z c t) = 0 := by
    intro t ht
    have hn : physicalPoint e z c t ∉ tsupport f := by
      intro hs
      apply ht.2
      exact ⟨physicalPoint e z c t,
        ⟨hfS hs, physicalPoint_isBoundaryPoint e z c
          P.modelPoint_mem_frontier (hSD ht.1)⟩,
        boundaryCoordinate_physicalPoint e z c (hSD ht.1)⟩
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  calc
    _ = ∫ p in B, v p * f p ∂ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ = ∫ t, v (physicalPoint e z c t) * f (physicalPoint e z c t)
        ∂lengthMeasure e z c g K := by
      rw [← hmap]
      exact integral_map hg (hmap.symm ▸ hi.restrict.aestronglyMeasurable)
    _ = ∫ t, n t * f (physicalPoint e z c t)
        ∂lengthMeasure e z c g K := integral_congr_ae hparam
    _ = ∫ t, n t * f (physicalPoint e z c t)
        ∂lengthMeasure e z c g S := by
      simp only [lengthMeasure, ← restrict_withDensity']
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isCompact_boundaryParameters e z P.compact_buffer).measurableSet
          hKS hzeroK).symm

end SteklovLean.RiemannianPhysicalBoundaryPair

/-- info: 'SteklovLean.RiemannianPhysicalBoundaryPair.integral_pair_eq_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalBoundaryPair.integral_pair_eq_buffer
