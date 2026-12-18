module

public import SteklovLean.AsymptoticRadialUniqueness
public import SteklovLean.RegularEndCompactCore

@[expose] public section

/-! Physical radial limits of the original graph height from its residual bound. -/
noncomputable section
open Filter Set Bundle Manifold
open scoped Topology
namespace SteklovLean.RegularEndHeightLimits
open RegularEndGraph RegularEndCompactCore ImmersionCoordinates
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The actual graph remainder tends to zero on every fixed physical ray. -/
theorem residual_tendsto (D : ExteriorRegularGraphEnd F) (θ : ℝ) :
    Tendsto (fun r ↦ polarRegularResidual D.f D.a D.b D.C r θ) atTop (𝓝 0) := by
  apply AsymptoticRadialUniqueness.tendsto_zero_of_decay tendsto_id D.A₀ 2 (by norm_num)
  filter_upwards [eventually_gt_atTop D.R] with r hr
  have hr0 := D.hR.trans hr
  have hx : D.R < ‖polarBase r θ‖ := by rw [norm_polarBase r θ hr0]; exact hr
  have hb := D.residual_value ⟨polarBase r θ, hx⟩
  simpa only [cartesianRegularResidual_polarBase D.f D.a D.b D.C hr0,
    norm_polarBase r θ hr0, id_eq] using hb

/-- After subtracting its logarithmic term the original height tends to its constant term. -/
theorem height_sub_log_tendsto (D : ExteriorRegularGraphEnd F) (θ : ℝ) :
    Tendsto (fun r ↦ D.f (polarBase r θ) - D.a * Real.log r) atTop (𝓝 D.b) := by
  have h := ((residual_tendsto D θ).add
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun r : ℝ ↦ (D.C.1 * Real.cos θ + D.C.2 * Real.sin θ) / r)
        atTop (𝓝 0))).add (tendsto_const_nhds (x := D.b))
  convert h using 1
  · funext r
    unfold polarRegularResidual polarLogResidual polarDipole polarHeight polarBase
    ring
  · simp

/-- The actual height is sublinear in physical radius. -/
theorem height_div_radius_tendsto (D : ExteriorRegularGraphEnd F) (θ : ℝ) :
    Tendsto (fun r ↦ D.f (polarBase r θ) / r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := ((height_sub_log_tendsto D θ).div_atTop tendsto_id).add
    (hlog.const_mul D.a)
  simp only [id_eq] at h
  convert h using 1
  · funext r
    ring
  · simp

/-- The logarithmic slope in the source graph data is recovered by the actual height. -/
theorem height_div_log_tendsto (D : ExteriorRegularGraphEnd F) (θ : ℝ) :
    Tendsto (fun r ↦ D.f (polarBase r θ) / Real.log r) atTop (𝓝 D.a) := by
  have h := ((height_sub_log_tendsto D θ).div_atTop Real.tendsto_log_atTop).add
    (tendsto_const_nhds (x := D.a))
  have h' : Tendsto (fun r ↦ (D.f (polarBase r θ) - D.a * Real.log r) /
      Real.log r + D.a) atTop (𝓝 D.a) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hn : Real.log r ≠ 0 := ne_of_gt (Real.log_pos hr)
  field_simp
  ring
end SteklovLean.RegularEndHeightLimits

/-- info: 'SteklovLean.RegularEndHeightLimits.residual_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightLimits.residual_tendsto

/-- info: 'SteklovLean.RegularEndHeightLimits.height_sub_log_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightLimits.height_sub_log_tendsto

/-- info: 'SteklovLean.RegularEndHeightLimits.height_div_radius_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightLimits.height_div_radius_tendsto

/-- info: 'SteklovLean.RegularEndHeightLimits.height_div_log_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightLimits.height_div_log_tendsto
