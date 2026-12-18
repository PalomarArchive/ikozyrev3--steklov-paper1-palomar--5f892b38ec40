module

public import SteklovLean.RiemannianChartConormal
public import SteklovLean.RiemannianBoundaryLength

@[expose] public section

/-! # The intrinsic boundary length multiplies the actual outward conormal
The metric, half-space frame and boundary parameter are identical to those
used by the physical Robin equation. This identifies the sign and density of
the normal flux, rather than introducing a separate boundary coefficient.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianBoundaryFlux
open FullChartAffineWeakJet FullChartBoundaryParameter RiemannianChartConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The length density is exactly the tangential entry of the bulk metric. -/
theorem density_eq_gram
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (z : E) (c : M) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    RiemannianBoundaryLength.density e g z c t =
      Real.sqrt (chartGram I (halfSpaceBasis e) c (physicalPoint e z c t) 1 1) := by
  intro instMetric
  rw [gram_inner I (halfSpaceBasis e) c _ (physicalPoint_mem_source e z c ht) 1 1]
  rfl

/-- The coefficient of every physical covector is precisely its outward
unit conormal evaluation times the same intrinsic boundary length. -/
theorem flux_eq_boundary_conormal
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (z : E) (c : M) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∀ ℓ : TangentSpace I (physicalPoint e z c t) →ₗ[ℝ] ℝ,
      -(∑ j : Fin 2, RiemannianChartFlux.fluxCoeff I (halfSpaceBasis e) c 0 j
        (physicalPoint e z c t) *
        ℓ (chartFrameFib I c (physicalPoint e z c t) (halfSpaceBasis e j))) =
          RiemannianBoundaryLength.density e g z c t *
            ℓ (conormal I (halfSpaceBasis e) c (physicalPoint e z c t)) := by
  intro instMetric ℓ
  rw [density_eq_gram e g z c ht]
  exact flux_eq_conormal I (halfSpaceBasis e) c _ (physicalPoint_mem_source e z c ht) ℓ

/-- In the actual half-space coordinates the unit conormal has negative
normal component and is orthogonal to every physical boundary direction. -/
theorem conormal_geometry
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (c p : M) (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let n := conormal I (halfSpaceBasis e) c p
    inner ℝ n n = 1 ∧
      coordinateFrame e
        ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p n) 0 < 0 ∧
      ∀ v : E, coordinateFrame e v 0 = 0 → inner ℝ n (chartFrameFib I c p v) = 0 := by
  intro instMetric n
  refine ⟨conormal_unit I (halfSpaceBasis e) c p hp, ?_, ?_⟩
  · rw [FullChartMetricConormal.coordinateFrame_apply_eq_repr]
    exact conormal_outward I (halfSpaceBasis e) c p hp
  · intro v hv
    rw [FullChartMetricConormal.coordinateFrame_apply_eq_repr] at hv
    exact conormal_orthogonal_tangent I (halfSpaceBasis e) c p hp v hv

end SteklovLean.RiemannianBoundaryFlux

/-- info: 'SteklovLean.RiemannianBoundaryFlux.flux_eq_boundary_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryFlux.flux_eq_boundary_conormal

/-- info: 'SteklovLean.RiemannianBoundaryFlux.conormal_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryFlux.conormal_geometry
