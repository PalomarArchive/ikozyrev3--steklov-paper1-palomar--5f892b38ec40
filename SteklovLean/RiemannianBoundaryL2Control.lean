module

public import SteklovLean.RiemannianGlobalBoundaryMeasure

@[expose] public section

/-! # Local parameter L2 mass controlled by actual global boundary mass

The positive induced length density on a compact parameter interval and
the exact physical chart measure give a bound uniform in the boundary field.
-/

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryL2Control

open BoundaryInteriorAtlas RiemannianGlobalBoundaryMeasure RiemannianPhysicalBoundaryMeasure
open FullChartBoundaryParameter RiemannianBoundaryLengthMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- Every compact valid boundary parameter set has its unweighted L2
reading controlled by the original global metric boundary L2 mass. -/
theorem exists_bound (z : E) (c : M)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ B > 0, ∀ f : M → ℝ, Continuous f →
      (∫ t in S, (f (physicalPoint e z c t))^2) ≤
        B * ∫ p, (f p)^2 ∂boundaryMeasure e C g hb := by
  let ν := boundaryMeasure e C g hb
  let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
  obtain ⟨a, b, ha, _hab, hlow, _hupp⟩ :=
    exists_lengthMeasure_comparison e z c g hz hS hSD
  have hrestrict : lengthMeasure e z c g S =
      (lengthMeasure e z c g (parameterDomain e z c)).restrict S := by
    simp only [lengthMeasure, restrict_withDensity',
      Measure.restrict_restrict_of_subset hSD]
  have hle : lengthMeasure e z c g S ≤ lengthMeasure e z c g (parameterDomain e z c) := by
    rw [hrestrict]
    exact Measure.restrict_le_self
  have hpoint := aemeasurable_physicalPoint_length e z c g hz
  have hpointS : AEMeasurable (physicalPoint e z c) (lengthMeasure e z c g S) := by
    rw [hrestrict]
    exact hpoint.restrict
  have hmap : Measure.map (physicalPoint e z c) (lengthMeasure e z c g S) ≤ ν := by
    apply (Measure.map_mono_of_aemeasurable hle hpoint).trans
    change chartMeasure e z c g ≤ ν
    rw [← (boundaryMeasure_spec e C g hb).2.2 c z hz]
    exact Measure.restrict_le_self
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  intro f hf
  have hfi : Integrable (fun p ↦ (f p)^2) ν := by
    have hi := (hf.pow 2).continuousOn.integrableOn_compact hb (μ := ν)
    change Integrable (fun p ↦ (f p)^2)
      (ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) at hi
    have heq : ν.restrict (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) = ν :=
      (boundaryMeasure_spec e C g hb).2.1
    rwa [heq] at hi
  have hlocal := (hfi.mono_measure hmap).comp_aemeasurable hpointS
  have hline := integral_mono_measure hlow
    (Eventually.of_forall (fun t ↦ sq_nonneg (f (physicalPoint e z c t)))) hlocal
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hline
  have hglobal : (∫ t, (f (physicalPoint e z c t))^2 ∂lengthMeasure e z c g S) ≤
      ∫ p, (f p)^2 ∂ν := by
    rw [← integral_map hpointS (hfi.mono_measure hmap).aestronglyMeasurable]
    exact integral_mono_measure hmap (Eventually.of_forall (fun p ↦ sq_nonneg (f p))) hfi
  calc
    _ = a⁻¹ * (a * ∫ t in S, (f (physicalPoint e z c t))^2) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ a⁻¹ * ∫ p, (f p)^2 ∂ν :=
      mul_le_mul_of_nonneg_left (hline.trans hglobal) (inv_nonneg.mpr ha.le)

end SteklovLean.RiemannianBoundaryL2Control

/-- info: 'SteklovLean.RiemannianBoundaryL2Control.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryL2Control.exists_bound
