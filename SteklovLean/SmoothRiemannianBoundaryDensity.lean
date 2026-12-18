module

public import SteklovLean.RiemannianBoundaryLength
public import SteklovLean.FullChartBoundaryLineLocalization

@[expose] public section

/-! # Smoothness of the actual intrinsic boundary density

Retaining the smooth metric proves all orders of the same density already
used by the physical boundary measure. Its product with a genuine compact
chart localization is globally smooth, including across chart endpoints.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.SmoothRiemannianBoundaryDensity
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open ImmersionChartConormal RiemannianBoundaryLength FullChartBoundaryLineLocalization
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Forgetting regularity preserves the literal metric tensor. -/
def metricOne : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p) :=
  { g with contMDiff := g.contMDiff.of_le (by simp) }

theorem smooth_metricCoeff (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (metricCoeff e (metricOne e g) c i j) p := by
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let τ := trivializationAt E (TangentSpace I) c
  exact RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame τ (halfSpaceBasis e) I i j
    (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n := ∞) hp i)
    (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n := ∞) hp j)

/-- The density is the positive square root of the true tangential metric
coefficient, smooth at every valid boundary parameter. -/
theorem smooth_density (z : E) (c : M)
    (hz : z ∈ frontier (range I)) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContDiffAt ℝ ∞ (density e (metricOne e g) z c) t := by
  have h := ((smooth_metricCoeff e g c _ (physicalPoint_mem_source e z c ht) 1 1).comp t
    (contMDiffAt_physicalPoint_smooth e z c hz ht)).contDiffAt
  exact h.sqrt (ne_of_gt (metricCoeff_diag_pos e (metricOne e g) c _
    (physicalPoint_mem_source e z c ht) 1))

/-- Multiplying a compact smooth localization by physical length density
preserves smoothness on the entire line, not just on the chart domain. -/
theorem smooth_weighted (z : E) (c : M) (hz : z ∈ frontier (range I))
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwS : tsupport w ⊆ parameterDomain e z c) :
    ContDiff ℝ ∞ (fun t ↦ w t * density e (metricOne e g) z c t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ tsupport w
  · exact hw.contDiffAt.mul (smooth_density e g z c hz (hwS ht))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u hu
    simp only [hu, zero_mul, Pi.zero_apply]

/-- Multiplying a compact smooth localization by the reciprocal physical
length density is globally smooth.  Positivity of the genuine Riemannian
density supplies the inverse on the support; off that support the product is
locally zero. -/
theorem smooth_inverse_weighted (z : E) (c : M)
    (hz : z ∈ frontier (range I)) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwS : tsupport w ⊆ parameterDomain e z c) :
    ContDiff ℝ ∞ (fun t ↦ w t * (density e (metricOne e g) z c t)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ tsupport w
  · exact hw.contDiffAt.mul ((smooth_density e g z c hz (hwS ht)).inv
      (density_pos e (metricOne e g) z c (hwS ht)).ne')
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u hu
    simp only [hu, zero_mul, Pi.zero_apply]

/-- The actual zero-extended chart reading, with its density, is a smooth
compactly supported line scalar. -/
theorem lineWeight_properties (z : E) (c : M) (hz : z ∈ frontier (range I))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (chartAt (EuclideanHalfSpace 2) c).source) :
    ContDiff ℝ ∞ (fun t ↦ lineWeight e z c f t * density e (metricOne e g) z c t) ∧
    HasCompactSupport (fun t ↦ lineWeight e z c f t * density e (metricOne e g) z c t) := by
  refine ⟨smooth_weighted e g z c hz (contDiff_lineWeight e z c f hz hfc hfs hf) ?_,
    (compact_lineWeight e z c f hz hfc hfs).mul_right⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := tsupport_lineWeight_subset e z c f hz hfc hfs ht
  exact boundaryCoordinate_mem_domain e z c hz (hfs hp.1) hp.2

/-- The zero-extended chart cutoff times the inverse physical boundary
density is a smooth compactly supported scalar on the full coordinate line. -/
theorem inverse_lineWeight_properties (z : E) (c : M)
    (hz : z ∈ frontier (range I)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (chartAt (EuclideanHalfSpace 2) c).source) :
    ContDiff ℝ ∞ (fun t ↦
      lineWeight e z c f t * (density e (metricOne e g) z c t)⁻¹) ∧
    HasCompactSupport (fun t ↦
      lineWeight e z c f t * (density e (metricOne e g) z c t)⁻¹) := by
  refine ⟨smooth_inverse_weighted e g z c hz
      (contDiff_lineWeight e z c f hz hfc hfs hf) ?_,
    (compact_lineWeight e z c f hz hfc hfs).mul_right⟩
  intro t ht
  obtain ⟨p, hp, rfl⟩ := tsupport_lineWeight_subset e z c f hz hfc hfs ht
  exact boundaryCoordinate_mem_domain e z c hz (hfs hp.1) hp.2

end SteklovLean.SmoothRiemannianBoundaryDensity

/-- info: 'SteklovLean.SmoothRiemannianBoundaryDensity.smooth_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRiemannianBoundaryDensity.smooth_density

/-- info: 'SteklovLean.SmoothRiemannianBoundaryDensity.lineWeight_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRiemannianBoundaryDensity.lineWeight_properties

/-- info: 'SteklovLean.SmoothRiemannianBoundaryDensity.inverse_lineWeight_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRiemannianBoundaryDensity.inverse_lineWeight_properties
