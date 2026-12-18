module

public import SteklovLean.NormalVariationUniqueness
public import SteklovLean.ConformalContinuationFlowUniqueness

@[expose] public section

/-! Independence of normal variations from a smooth metric continuation in
one physical coordinate system, with old-side containment derived. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalNormalContinuationUniqueness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ConformalRegionConnectionUniqueness
open ConformalContinuationFlowUniqueness
variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)



variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
          letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
          ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
            (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)




/-- Two actual metric continuations with common old-side tensor and normal
initial phases yield the same old-side normal variation. Neither common
trajectory containment nor connection equality is a hypothesis. -/
theorem exists_normal_variation_eq
    {R : ℝ} (hR : 0 < R)
    (hSU : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ U)
    (hSV : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ V)
    (hmetric : EqOn (regionTensor U hU hne g centre) (regionTensor V hV hneV gV centreV)
      (Ioc (-R) 0 ×ˢ Ioo (-R) R))
    {α β : Plane → Plane × Plane} {ι : ℝ → Plane × Plane} {Wα Wβ : Set Plane}
    (hWα : IsOpen Wα) (hWβ : IsOpen Wβ) (h0α : (0,0) ∈ Wα) (h0β : (0,0) ∈ Wβ)
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hiα : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = ι θ)
    (hiβ : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = ι θ)
    (hseam : ∀ θ, (ι θ).1 = (0,θ)) (hv : 0 < (ι 0).2.1)
    (hdα : ∀ p ∈ Wα, HasDerivAt (fun t => α (t,p.2))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.1)
    (hdβ : ∀ p ∈ Wβ, HasDerivAt (fun t => β (t,p.2))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.1) :
    ∃ r : ℝ, 0 < r ∧ ∀ θ ∈ Ioo (-r) r, ∀ t ∈ Ioc (-r) 0, α (t,θ) = β (t,θ) := by
  have h0U : ((0,0) : Plane) ∈ U :=
    hSU ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, hR⟩⟩
  have hι : ι 0 ∈ U ×ˢ (univ : Set Plane) := by
    exact ⟨by rw [hseam]; exact h0U, mem_univ _⟩
  have hf := ((region_spray_smooth U hU hne g centre).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds hι)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  exact NormalVariationUniqueness.exists_old_side_eq hWα hWβ h0α h0β hα hβ
    hiα hiβ hseam hv hdα hdβ hf hR
    (regionConnection_eq_on_old_rectangle U hU hne g centre V hV hneV gV centreV hSU hSV hmetric)

end SteklovLean.ConformalNormalContinuationUniqueness

/-- info: 'SteklovLean.ConformalNormalContinuationUniqueness.exists_normal_variation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalContinuationUniqueness.exists_normal_variation_eq
