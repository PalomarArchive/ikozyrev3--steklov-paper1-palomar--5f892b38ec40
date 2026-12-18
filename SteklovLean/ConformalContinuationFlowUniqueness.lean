module

public import SteklovLean.ConformalContinuationAgreement
public import SteklovLean.SmoothFieldOneSidedUniqueness

@[expose] public section

/-! Uniform old-side comparison of flows of actual continued metrics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalContinuationFlowUniqueness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ClosableManifold
variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)



theorem region_spray_smooth : ContDiffOn ℝ ∞
    (fun q : Plane × Plane => (q.2, -(regionConnection U hU hne g centre q.1 q.2 q.2)))
    (U ×ˢ (univ : Set Plane)) := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun q : U => TangentSpace 𝓘(ℝ, Plane) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun q : U => TangentSpace 𝓘(ℝ, Plane) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  change ContDiffOn ℝ ∞ (RiemannianSmoothChristoffel.spray 𝓘(ℝ, Plane) centre) (U ×ˢ univ)
  simpa only [region_chartU U hU hne centre] using
    RiemannianSmoothChristoffel.smooth_spray 𝓘(ℝ, Plane) (Basis.finTwoProd ℝ) centre

variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
          letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
          ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
            (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)



/-- The actual geodesic families agree uniformly on the old side when their
actual connections agree there and their nearby initial phases match. -/
theorem exists_old_side_flow_eq {P : Type*} [PseudoMetricSpace P]
    {S : Set Plane} {x₀ : P} {q₀ : Plane × Plane} {α β : P × ℝ → Plane × Plane}
    (hq₀ : q₀.1 ∈ U)
    (hconn : EqOn (regionConnection U hU hne g centre)
      (regionConnection V hV hneV gV centreV) S)
    (hα : ContinuousAt α (x₀, (0 : ℝ))) (hβ : ContinuousAt β (x₀, (0 : ℝ)))
    (hα0 : α (x₀,0) = q₀) (hβ0 : β (x₀,0) = q₀)
    (hinit : ∀ᶠ x in 𝓝 x₀, α (x,0) = β (x,0))
    (hdα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => α (p.1,t))
        ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => β (p.1,t))
        ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.2)
    (hS : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 → (β p).1 ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  have hf := ((region_spray_smooth U hU hne g centre).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hq₀, mem_univ _⟩)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  apply SmoothFieldOneSidedUniqueness.exists_old_side_eq_of_eqOn
    (K := Prod.fst ⁻¹' S)
    (f := fun q : Plane × Plane => (q.2, -(regionConnection U hU hne g centre q.1 q.2 q.2)))
    (g := fun q : Plane × Plane => (q.2, -(regionConnection V hV hneV gV centreV q.1 q.2 q.2)))
    hf _ hα hβ hα0 hβ0 hinit hdα hdβ hS
  intro q hq
  dsimp only
  rw [hconn hq]

end SteklovLean.ConformalContinuationFlowUniqueness

/-- info: 'SteklovLean.ConformalContinuationFlowUniqueness.region_spray_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuationFlowUniqueness.region_spray_smooth

/-- info: 'SteklovLean.ConformalContinuationFlowUniqueness.exists_old_side_flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuationFlowUniqueness.exists_old_side_flow_eq
