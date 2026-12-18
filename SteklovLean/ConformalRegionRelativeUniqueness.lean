module

public import SteklovLean.ConformalContinuationFlowUniqueness
public import SteklovLean.SmoothFieldRelativeUniqueness

@[expose] public section

/-! Relative uniqueness for the actual continued metric geodesic field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalRegionRelativeUniqueness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ClosableManifold
variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)




theorem exists_old_side_eq {P : Type*} [PseudoMetricSpace P]
    {W : Set (P × ℝ)} {x₀ : P} {q₀ : Plane × Plane} {α β : P × ℝ → Plane × Plane}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W) (hq₀ : q₀.1 ∈ U)
    (hα : ContinuousOn α (W ∩ (univ ×ˢ Iic 0)))
    (hβ : ContinuousOn β (W ∩ (univ ×ˢ Iic 0)))
    (hα0 : α (x₀,0) = q₀) (hβ0 : β (x₀,0) = q₀)
    (hinit : ∀ x, (x,0) ∈ W → α (x,0) = β (x,0))
    (hdα : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => α (p.1,t))
        ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) (Iic 0) p.2)
    (hdβ : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => β (p.1,t))
        ((β p).2, -(regionConnection U hU hne g centre (β p).1 (β p).2 (β p).2)) (Iic 0) p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  have hf := ((ConformalContinuationFlowUniqueness.region_spray_smooth U hU hne g centre).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hq₀, mem_univ _⟩)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  exact SmoothFieldRelativeUniqueness.exists_old_side_eq hW h0 hf
    hα hβ hα0 hβ0 hinit hdα hdβ

end SteklovLean.ConformalRegionRelativeUniqueness

/-- info: 'SteklovLean.ConformalRegionRelativeUniqueness.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegionRelativeUniqueness.exists_old_side_eq
