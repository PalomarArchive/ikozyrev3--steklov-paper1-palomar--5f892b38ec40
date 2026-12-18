module

public import SteklovLean.CovariantHessianTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! Transport the actual phase ODE through a chart change. The Hessian term
cancels using the inhomogeneous Christoffel law; all derivatives may be within
a one-sided time domain. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.GeodesicChartTransport
open CovariantHessianTransition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second chart derivative cancels precisely the inhomogeneous term in
the transformed geodesic acceleration. -/
theorem acceleration_transform (A : E →L[ℝ] E) (B : E → E → E)
    (Γ Δ : E →L[ℝ] E →L[ℝ] E) (htrans : ChristoffelTransformAt A B Γ Δ) (v : E) :
    B v v + A (-(Δ v v)) = -(Γ (A v) (A v)) := by
  rw [map_neg, htrans v v]
  abel

/-- Chain rule for the whole phase curve, valid including boundary times.
A is the chart differential along the original curve; B supplies its genuine
time derivative applied to velocity. -/
theorem phase_hasDerivWithinAt
    {T : E → E} {γ v : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] E} {Γ Δ : E →L[ℝ] E →L[ℝ] E}
    {J : Set ℝ} {S : Set E} {t : ℝ}
    (hT : HasFDerivWithinAt T (A t) S (γ t))
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v (-(Δ (v t) (v t))) J t)
    (hA : HasDerivWithinAt A (B (v t)) J t)
    (hmap : MapsTo γ J S)
    (htrans : ChristoffelTransformAt (A t) (fun u w => B u w) Γ Δ) :
    HasDerivWithinAt (fun s => (T (γ s), A s (v s)))
      (A t (v t), -(Γ (A t (v t)) (A t (v t)))) J t := by
  have hpos := hT.comp_hasDerivWithinAt t hγ hmap
  have hvel := hA.clm_apply hv
  rw [acceleration_transform (A t) (fun u w => B u w) Γ Δ htrans (v t)] at hvel
  exact hpos.prodMk hvel

end SteklovLean.GeodesicChartTransport

/-- info: 'SteklovLean.GeodesicChartTransport.acceleration_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeodesicChartTransport.acceleration_transform

/-- info: 'SteklovLean.GeodesicChartTransport.phase_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GeodesicChartTransport.phase_hasDerivWithinAt
