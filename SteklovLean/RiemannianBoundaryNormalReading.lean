module

public import SteklovLean.RiemannianBoundaryFlux

@[expose] public section

/-! The actual metric unit normal reading of a density-weighted boundary flux. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianBoundaryNormalReading
open FullChartAffineWeakJet FullChartBoundaryParameter
open RiemannianChartConormal RiemannianChartFlux RiemannianBoundaryLength
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Cancel the genuine positive length density. The coefficients on the left
are those of the already constructed outward unit vector in the actual frame. -/
theorem of_flux (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (z : E) (c : M) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∀ (ξ : Fin 2 → ℝ) (R : ℝ),
      -(∑ j, fluxCoeff I (halfSpaceBasis e) c 0 j (physicalPoint e z c t) * ξ j) =
        density e g z c t * R →
      (∑ j, conormalCoeff I (halfSpaceBasis e) c j (physicalPoint e z c t) * ξ j) = R := by
  intro instMetric ξ R hflux
  apply mul_left_cancel₀ (density_pos e g z c ht).ne'
  calc
    _ = -(∑ j, fluxCoeff I (halfSpaceBasis e) c 0 j (physicalPoint e z c t) * ξ j) := by
      rw [Finset.mul_sum, RiemannianBoundaryFlux.density_eq_gram e g z c ht]
      simp_rw [← mul_assoc, length_mul_conormalCoeff I (halfSpaceBasis e) c _
        (physicalPoint_mem_source e z c ht), neg_mul]
      simp only [Finset.sum_neg_distrib]
    _ = _ := hflux

end SteklovLean.RiemannianBoundaryNormalReading

/-- info: 'SteklovLean.RiemannianBoundaryNormalReading.of_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryNormalReading.of_flux
