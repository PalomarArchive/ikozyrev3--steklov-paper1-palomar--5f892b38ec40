module

public import SteklovLean.ConformalNormalVariationUnitSpeed

@[expose] public section

/-! Identify the actual derivative fields of a smooth geodesic phase
variation, including their geodesic equation and seam tangent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.ConformalNormalVariationFields
open ProductHalfPlaneC1Splice ConformalFermiMixedVariation ConformalNormalVariationUnitSpeed

theorem normalField_eq_velocity {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (hβ : ContDiffOn ℝ ∞ β W) {p : Plane} (hp : p ∈ W)
    (htime : HasDerivAt (fun u => (β (u, p.2)).1) (β p).2 p.1) :
    normalField (fun q => (β q).1) p.1 p.2 = (β p).2 := by
  exact radial_vector_eq_velocity
    ((hβ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) htime

/-- The position derivative field satisfies the geodesic equation because
it agrees locally, not just at a point, with the constructed phase velocity. -/
theorem normalField_geodesic {W : Set Plane} {β : Plane → Plane × Plane}
    (Γ : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (hW : IsOpen W) (hβ : ContDiffOn ℝ ∞ β W)
    (hode : ∀ p ∈ W, HasDerivAt (fun u => β (u, p.2))
      ((β p).2, -(Γ (β p).1 (β p).2 (β p).2)) p.1)
    {p : Plane} (hp : p ∈ W) :
    HasDerivAt (fun u => normalField (fun q => (β q).1) u p.2)
      (-(Γ (β p).1 (normalField (fun q => (β q).1) p.1 p.2)
        (normalField (fun q => (β q).1) p.1 p.2))) p.1 := by
  have he : (fun u => normalField (fun q => (β q).1) u p.2) =ᶠ[𝓝 p.1]
      (fun u => (β (u, p.2)).2) := by
    have hc : ContinuousAt (fun u : ℝ => ((u, p.2) : Plane)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc (hW.mem_nhds hp)] with u hu
    exact normalField_eq_velocity hW hβ hu (hode _ hu).fst
  rw [normalField_eq_velocity hW hβ hp (hode p hp).fst]
  exact HasDerivAt.congr_of_eventuallyEq (hode p hp).snd he

/-- The angular derivative at the seam is the actual coordinate tangent. -/
theorem angularField_at_seam {W : Set Plane} {f : Plane → Plane}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hseam : ∀ θ : ℝ, (0, θ) ∈ W → f (0, θ) = (0, θ))
    {θ : ℝ} (hθ : ((0, θ) : Plane) ∈ W) :
    angularField f 0 θ = (0, 1) := by
  have he : (fun η => f (0, η)) =ᶠ[𝓝 θ] (fun η : ℝ => ((0, η) : Plane)) := by
    have hc : ContinuousAt (fun η : ℝ => ((0, η) : Plane)) θ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc (hW.mem_nhds hθ)] with η hη
    exact hseam η hη
  have hd := angular_hasDerivAt ((hf.contDiffAt (hW.mem_nhds hθ)).of_le (by simp))
  exact hd.unique
    (((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ)).congr_of_eventuallyEq he)

end SteklovLean.ConformalNormalVariationFields

/-- info: 'SteklovLean.ConformalNormalVariationFields.normalField_eq_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalVariationFields.normalField_eq_velocity

/-- info: 'SteklovLean.ConformalNormalVariationFields.normalField_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalVariationFields.normalField_geodesic

/-- info: 'SteklovLean.ConformalNormalVariationFields.angularField_at_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalVariationFields.angularField_at_seam
