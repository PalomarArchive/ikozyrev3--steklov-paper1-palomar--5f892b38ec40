module

public import SteklovLean.CatenoidalGraphAffineRigidity
public import SteklovLean.RegularEndClassicalAsymptoticFlux

@[expose] public section

/-! Zero physical asymptotic data detects affine coefficients in the original end frame. -/
noncomputable section
open Filter Set Bundle Manifold
open scoped Topology Interval
namespace SteklovLean.CatenoidalEndAffineData
open RegularEndGraph RegularEndCompactCore ImmersionCoordinates RegularEndSmoothParametrization
open RegularEndClassicalPullback RegularEndClassicalAsymptoticFlux
open RegularEndCoordinateGrowth RegularEndAsymptoticHead RegularEndAsymptoticJetBounds
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- An affine scalar function of the original immersion, expressed in its end frame. -/
def frameAffine (D : ExteriorRegularGraphEnd F) (p q z w : ℝ) (x : M) : ℝ :=
  p * ambientCoordinate 0 (D.frame (F.toFun x)) +
    q * ambientCoordinate 1 (D.frame (F.toFun x)) +
    z * ambientCoordinate 2 (D.frame (F.toFun x)) + w

/-- Its original scalar pullback is the literal affine expression on the physical graph. -/
theorem pullback_frameAffine (D : ExteriorRegularGraphEnd F) (p q z w θ : ℝ)
    {r : ℝ} (hr : max D.R 1 < r) :
    pullback D (frameAffine D p q z w) (polarBase r θ) =
      CatenoidalGraphAffineRigidity.ray D p q z w r θ := by
  have hr0 : 0 < r := lt_trans zero_lt_one (max_lt_iff.mp hr).2
  let x : positiveExteriorBase D.R := ⟨polarBase r θ, by
    simp only [Set.mem_ofPred_eq, norm_polarBase r θ hr0]
    exact max_lt_iff.mp hr⟩
  have h := pullback_chart D (frameAffine D p q z w) x
  change pullback D (frameAffine D p q z w) (polarBase r θ) = _ at h
  rw [h]
  unfold frameAffine
  rw [D.immersion_chart]
  simp [positiveExteriorGraphAmbient3, graphMap, x,
    CatenoidalGraphAffineRigidity.ray, polarBase, graphAmbientToAmbient3]

/-- Zero six-term data forces actual values to tend to zero on each original physical ray. -/
theorem zero_expansion_tendsto (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : HasExpansion D u 0) {θ : ℝ} (hθ : θ ∈ Ι 0 (2 * Real.pi)) :
    Tendsto (fun r : ℝ ↦ pullback D u (polarBase r θ)) atTop (𝓝 0) := by
  obtain ⟨E, _, hE⟩ := hu
  apply (tendsto_comp_val_Ioi_atTop (a := max D.R 1)).mp
  apply AsymptoticRadialUniqueness.tendsto_zero_of_decay
    (tendsto_comp_val_Ioi_atTop.mpr tendsto_id) E 2 (by norm_num)
  filter_upwards [hE] with r hr
  have h := (hr θ hθ).1
  simpa [value, growing, decaying] using h

/-- On a catenoidal end, vanishing physical data of an affine immersion function
forces all four coefficients in the actual end frame to vanish. -/
theorem coefficients_zero_of_expansion (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (p q z w : ℝ) (hu : HasExpansion D (frameAffine D p q z w) 0) :
    p = 0 ∧ q = 0 ∧ z = 0 ∧ w = 0 := by
  have hθ (θ : ℝ) (hθ : θ ∈ Ι 0 (2 * Real.pi)) :
      Tendsto (fun r ↦ CatenoidalGraphAffineRigidity.ray D p q z w r θ) atTop (𝓝 0) := by
    apply (zero_expansion_tendsto D hu hθ).congr'
    filter_upwards [eventually_gt_atTop (max D.R 1)] with r hr
    exact pullback_frameAffine D p q z w θ hr
  apply CatenoidalGraphAffineRigidity.coefficients_zero D ha p q z w
  · apply hθ
    rw [uIoc_of_le (by positivity)]
    constructor <;> nlinarith [Real.pi_pos]
  · apply hθ
    rw [uIoc_of_le (by positivity)]
    constructor <;> nlinarith [Real.pi_pos]
end SteklovLean.CatenoidalEndAffineData

/-- info: 'SteklovLean.CatenoidalEndAffineData.frameAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalEndAffineData.frameAffine

/-- info: 'SteklovLean.CatenoidalEndAffineData.pullback_frameAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalEndAffineData.pullback_frameAffine

/-- info: 'SteklovLean.CatenoidalEndAffineData.zero_expansion_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalEndAffineData.zero_expansion_tendsto

/-- info: 'SteklovLean.CatenoidalEndAffineData.coefficients_zero_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalEndAffineData.coefficients_zero_of_expansion
