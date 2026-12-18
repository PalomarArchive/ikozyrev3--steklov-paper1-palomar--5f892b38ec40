module

public import SteklovLean.FullChartGlobalBoundaryMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.OriginalBoundaryLengthIntegration
open FullChartBoundaryParameter FullChartBoundaryLength FullChartBoundaryLengthMeasure
open FullChartPhysicalBoundaryMeasure FullChartGlobalBoundaryMeasure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- An integrable physical boundary function has its exact chart integral
with the immersion's length density. Only measurability for the actual
boundary measure is needed; no arbitrary extension off the boundary is used. -/
theorem integrable_integral_length (c : M) (z : E)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (f : M → ℝ)
    (hf : Integrable f ((boundaryMeasure e C F hb).restrict
      (chartAt (EuclideanHalfSpace 2) c).source)) :
    Integrable (fun t ↦ density e z c F t * f (physicalPoint e z c t))
      (volume.restrict (parameterDomain e z c)) ∧
    (∫ p in (chartAt (EuclideanHalfSpace 2) c).source, f p ∂boundaryMeasure e C F hb) =
      ∫ t in parameterDomain e z c, density e z c F t * f (physicalPoint e z c t) := by
  have hm := (boundaryMeasure_spec e C F hb).2.2 c z hz
  have hp := aemeasurable_physicalPoint_length e z c F hz
  have hf' : Integrable f (chartMeasure e z c F) := hm ▸ hf
  have hcomp := hf'.comp_aemeasurable hp
  have hρ : AEMeasurable (fun t ↦ ENNReal.ofReal (density e z c F t))
      (volume.restrict (parameterDomain e z c)) :=
    (show ContinuousOn (fun t ↦ ENNReal.ofReal (density e z c F t))
        (parameterDomain e z c) from fun _ ht ↦
      (ENNReal.continuous_ofReal.continuousAt.comp
        (contDiffAt_density e z c F hz ht).continuousAt).continuousWithinAt).aemeasurable
          (isOpen_parameterDomain e z c hz).measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict (parameterDomain e z c)),
      ENNReal.ofReal (density e z c F t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have he : (fun t ↦ (ENNReal.ofReal (density e z c F t)).toReal •
      (f ∘ physicalPoint e z c) t) =ᵐ[volume.restrict (parameterDomain e z c)]
      (fun t ↦ density e z c F t * f (physicalPoint e z c t)) := by
    filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
    rw [ENNReal.toReal_ofReal (density_pos e z c F ht).le]
    rfl
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hρ hfin).mp hcomp).congr he, ?_⟩
  rw [hm, chartMeasure, integral_map hp hf'.aestronglyMeasurable, lengthMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  exact integral_congr_ae he

end SteklovLean.OriginalBoundaryLengthIntegration

/-- info: 'SteklovLean.OriginalBoundaryLengthIntegration.integrable_integral_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalBoundaryLengthIntegration.integrable_integral_length
