module

public import SteklovLean.RegularEndHeightLimits

@[expose] public section

/-! Affine functions on an actual catenoidal graph cannot vanish at infinity. -/
noncomputable section
open Filter Set Bundle Manifold
open scoped Topology
namespace SteklovLean.CatenoidalGraphAffineRigidity
open RegularEndGraph RegularEndCompactCore ImmersionCoordinates RegularEndHeightLimits
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A literal affine scalar expression evaluated on the original graph ray. -/
def ray (D : ExteriorRegularGraphEnd F) (p q z w r θ : ℝ) : ℝ :=
  p * (r * Real.cos θ) + q * (r * Real.sin θ) + z * D.f (polarBase r θ) + w

/-- Division by physical radius reads the horizontal coefficient on each ray. -/
theorem ray_div_radius (D : ExteriorRegularGraphEnd F) (p q z w θ : ℝ) :
    Tendsto (fun r ↦ ray D p q z w r θ / r) atTop
      (𝓝 (p * Real.cos θ + q * Real.sin θ)) := by
  have h := ((tendsto_const_nhds (x := p * Real.cos θ + q * Real.sin θ)).add
    ((height_div_radius_tendsto D θ).const_mul z)).add
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun r : ℝ ↦ w / r) atTop (𝓝 0))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold ray
  field_simp

/-- Decay on the two original rays forces every affine coefficient to vanish
when the source logarithmic slope is nonzero. No minimality or PDE is assumed. -/
theorem coefficients_zero (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (p q z w : ℝ)
    (hπ : Tendsto (fun r ↦ ray D p q z w r Real.pi) atTop (𝓝 0))
    (hhalf : Tendsto (fun r ↦ ray D p q z w r (Real.pi / 2)) atTop (𝓝 0)) :
    p = 0 ∧ q = 0 ∧ z = 0 ∧ w = 0 := by
  have hp := tendsto_nhds_unique (ray_div_radius D p q z w Real.pi)
    (hπ.div_atTop tendsto_id)
  have hq := tendsto_nhds_unique (ray_div_radius D p q z w (Real.pi / 2))
    (hhalf.div_atTop tendsto_id)
  have hp0 : p = 0 := by simpa using hp
  have hq0 : q = 0 := by simpa using hq
  have hv : Tendsto (fun r ↦ z * D.f (polarBase r Real.pi) + w) atTop (𝓝 0) := by
    simpa only [ray, hp0, hq0, zero_mul, zero_add] using hπ
  have hzlim := ((height_div_log_tendsto D Real.pi).const_mul z).add
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun r : ℝ ↦ w / Real.log r) atTop (𝓝 0))
  have hzlim' : Tendsto (fun r ↦ (z * D.f (polarBase r Real.pi) + w) / Real.log r)
      atTop (𝓝 (z * D.a)) := by
    simpa only [add_div, mul_div_assoc, add_zero] using hzlim
  have hz : z * D.a = 0 := tendsto_nhds_unique hzlim'
    (hv.div_atTop Real.tendsto_log_atTop)
  have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_right ha
  have hw : Tendsto (fun _ : ℝ ↦ w) atTop (𝓝 0) := by
    simpa only [hz0, zero_mul, zero_add] using hv
  exact ⟨hp0, hq0, hz0, tendsto_nhds_unique tendsto_const_nhds hw⟩
end SteklovLean.CatenoidalGraphAffineRigidity

/-- info: 'SteklovLean.CatenoidalGraphAffineRigidity.ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalGraphAffineRigidity.ray

/-- info: 'SteklovLean.CatenoidalGraphAffineRigidity.ray_div_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalGraphAffineRigidity.ray_div_radius

/-- info: 'SteklovLean.CatenoidalGraphAffineRigidity.coefficients_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalGraphAffineRigidity.coefficients_zero
