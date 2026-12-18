module

public import SteklovLean.ConformalRegionConnectionUniqueness

@[expose] public section

/-! The coefficient agreement retained by physical continuation witnesses
implies agreement of their actual intrinsic connections on the old side. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalContinuationAgreement
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ConformalRegionConnectionUniqueness
variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)


/-- Read the actual region metric as the constructed coefficient tensor. -/
theorem regionTensor_eq_coefficients (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    {x : Plane} (hx : x ∈ U) : regionTensor U hU hne g centre x = tensor A B C x := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [regionTensor_apply U hU hne g centre ⟨x,hx⟩]
  exact congrArg (fun L => L v w) (hmetric ⟨x,hx⟩)

variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
          letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
          ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
            (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)


/-- Both coefficient triples agree with the SAME old-side data. This derives
connection equality from precisely the data supplied by metric continuation. -/
theorem connections_eq_on_old_rectangle
    (A B C A' B' C' A₀ B₀ C₀ : Plane → ℝ) {r : ℝ}
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    (hmetricV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
      letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
      ∀ q : V, gV.inner q = tensor A' B' C' q.1)
    (hSU : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ U)
    (hSV : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ V)
    (hA : EqOn A A₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB : EqOn B B₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC : EqOn C C₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hA' : EqOn A' A₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hB' : EqOn B' B₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hC' : EqOn C' C₀ (Ioc (-r) 0 ×ˢ Ioo (-r) r)) :
    EqOn (regionConnection U hU hne g centre) (regionConnection V hV hneV gV centreV)
      (Ioc (-r) 0 ×ˢ Ioo (-r) r) := by
  apply regionConnection_eq_on_old_rectangle U hU hne g centre V hV hneV gV centreV hSU hSV
  intro x hx
  rw [regionTensor_eq_coefficients U hU hne g centre A B C hmetric (hSU hx),
    regionTensor_eq_coefficients V hV hneV gV centreV A' B' C' hmetricV (hSV hx)]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [tensor_apply, hA hx, hB hx, hC hx, hA' hx, hB' hx, hC' hx]

end SteklovLean.ConformalContinuationAgreement

/-- info: 'SteklovLean.ConformalContinuationAgreement.regionTensor_eq_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuationAgreement.regionTensor_eq_coefficients

/-- info: 'SteklovLean.ConformalContinuationAgreement.connections_eq_on_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuationAgreement.connections_eq_on_old_rectangle
