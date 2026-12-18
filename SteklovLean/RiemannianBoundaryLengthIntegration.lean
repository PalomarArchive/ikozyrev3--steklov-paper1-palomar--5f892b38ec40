module

public import SteklovLean.RiemannianGlobalBoundaryMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianBoundaryLengthIntegration
open FullChartBoundaryParameter RiemannianBoundaryLength RiemannianBoundaryLengthMeasure
open RiemannianPhysicalBoundaryMeasure RiemannianGlobalBoundaryMeasure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- An integrable physical boundary function has its exact chart integral
with the intrinsic length density. Only measurability for the actual
boundary measure is needed; no arbitrary extension off the boundary is used. -/
theorem integrable_integral_length (c : M) (z : E)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (f : M → ℝ)
    (hf : Integrable f ((boundaryMeasure e C g hb).restrict
      (chartAt (EuclideanHalfSpace 2) c).source)) :
    Integrable (fun t ↦ density e g z c t * f (physicalPoint e z c t))
      (volume.restrict (parameterDomain e z c)) ∧
    (∫ p in (chartAt (EuclideanHalfSpace 2) c).source, f p ∂boundaryMeasure e C g hb) =
      ∫ t in parameterDomain e z c, density e g z c t * f (physicalPoint e z c t) := by
  have hm := (boundaryMeasure_spec e C g hb).2.2 c z hz
  have hp := aemeasurable_physicalPoint_length e z c g hz
  have hf' : Integrable f (chartMeasure e z c g) := hm ▸ hf
  have hcomp := hf'.comp_aemeasurable hp
  have hρ : AEMeasurable (fun t ↦ ENNReal.ofReal (density e g z c t))
      (volume.restrict (parameterDomain e z c)) :=
    (show ContinuousOn (fun t ↦ ENNReal.ofReal (density e g z c t))
        (parameterDomain e z c) from fun _ ht ↦
      (ENNReal.continuous_ofReal.continuousAt.comp
        (contDiffAt_density e g z c hz ht).continuousAt).continuousWithinAt).aemeasurable
          (isOpen_parameterDomain e z c hz).measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict (parameterDomain e z c)),
      ENNReal.ofReal (density e g z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have he : (fun t ↦ (ENNReal.ofReal (density e g z c t)).toReal •
      (f ∘ physicalPoint e z c) t) =ᵐ[volume.restrict (parameterDomain e z c)]
      (fun t ↦ density e g z c t * f (physicalPoint e z c t)) := by
    filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
    rw [ENNReal.toReal_ofReal (density_pos e g z c ht).le]
    rfl
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hρ hfin).mp hcomp).congr he, ?_⟩
  rw [hm, chartMeasure, integral_map hp hf'.aestronglyMeasurable, lengthMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  exact integral_congr_ae he

end SteklovLean.RiemannianBoundaryLengthIntegration

/-- info: 'SteklovLean.RiemannianBoundaryLengthIntegration.integrable_integral_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthIntegration.integrable_integral_length
