module

public import SteklovLean.RegularEndAsymptoticFluxLimit

@[expose] public section

/-! # Classical scalar readings in the original end chart
The original open chart defines the Cartesian pullback. Local C1 regularity
on the actual end gives its regularity and literal differential readings;
no global extension regularity or independent covector agreement is assumed.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.RegularEndClassicalPullback
open ImmersionCoordinates RegularEndCompactCore RegularEndSmoothParametrization
open RegularEndTangentFrame RegularEndSectionConormal RegularEndSectionCurve RegularEndGraph

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The scalar pullback through the original chart. Its values off the open
Cartesian domain are immaterial; regularity is asserted only on that domain. -/
def pullback (D : ExteriorRegularGraphEnd F) (u : M → ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  letI := positiveExteriorBaseChartedSpace D.R
  u (D.chart ((positiveExteriorBaseSubtypePartialDiffeomorph D.R).symm x) : M)

theorem pullback_chart (D : ExteriorRegularGraphEnd F) (u : M → ℝ)
    (x : positiveExteriorBase D.R) : pullback D u x.1 = u (D.chart x : M) := by
  let := positiveExteriorBaseChartedSpace D.R
  exact congrArg (fun y ↦ u (D.chart y : M))
    ((positiveExteriorBaseSubtypePartialDiffeomorph D.R).left_inv (Set.mem_univ x))

/-- C1 regularity is transported locally from the actual end, not from a
globally smooth extension of the Cartesian function. -/
theorem contDiffAt_pullback (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (x : positiveExteriorBase D.R) :
    ContDiffAt ℝ 1 (pullback D u) x.1 := by
  let := positiveExteriorBaseChartedSpace D.R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph D.R
  have hx : x ∈ Φ.source := Set.mem_univ x
  have hi := (Φ.symm.contMDiffOn_toFun (Φ x) (Φ.map_source hx)).contMDiffAt
    (Φ.symm.open_source.mem_nhds (Φ.map_source hx))
  have he : Φ.symm x.1 = x := Φ.left_inv hx
  have hP : ContMDiffAt positiveExteriorGraphModel I 1
      (fun y ↦ (D.chart y : M)) x := (D.chart_contMDiff_two.of_le (by norm_num)) x
  have hU := (hu (D.chart x : M) (D.chart x).2).contMDiffAt
    (D.endSet_open.mem_nhds (D.chart x).2)
  have hUP := hU.comp x hP
  rw [← he] at hUP
  exact (hUP.comp x.1 hi).contDiffAt

/-- The true manifold covector in the original tangent frame is the
ordinary derivative of the original Cartesian pullback. -/
theorem mvfderiv_tangentFrame (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (x : positiveExteriorBase D.R)
    (v : WithLp 2 (ℝ × ℝ)) :
    mvfderiv I u (D.chart x : M) (tangentFrame D x v) = fderiv ℝ (pullback D u) x.1 v := by
  let := positiveExteriorBaseChartedSpace D.R
  let P : positiveExteriorBase D.R → M := fun y ↦ (D.chart y : M)
  let proj : positiveExteriorBase D.R → WithLp 2 (ℝ × ℝ) := Subtype.val
  have hU := ((hu (P x) (D.chart x).2).contMDiffAt
    (D.endSet_open.mem_nhds (D.chart x).2)).mdifferentiableAt (by norm_num)
  have hP := (D.chart_isLocalDiffeomorph x).mdifferentiableAt (by norm_num)
  have hproj := (positiveExteriorBaseSubtypePartialDiffeomorph D.R).mdifferentiableAt
    (by norm_num) (Set.mem_univ x)
  have hf := (contDiffAt_pullback D hu x).differentiableAt one_ne_zero
  have he : u ∘ P = pullback D u ∘ proj := funext fun y ↦ (pullback_chart D u y).symm
  have h₁ := mvfderiv_comp_apply x hU hP ((baseTangentEquiv x).symm v)
  have h₂ := mvfderiv_comp_apply x hf.mdifferentiableAt hproj ((baseTangentEquiv x).symm v)
  rw [he] at h₁
  rw [h₂] at h₁
  have hscalar : mvfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (pullback D u) x.1 =
      fderiv ℝ (pullback D u) x.1 := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    rfl
  rw [hscalar] at h₁
  change fderiv ℝ (pullback D u) x.1
    (baseTangentEquiv x ((baseTangentEquiv x).symm v)) =
      mvfderiv I u (D.chart x : M) (tangentFrame D x v) at h₁
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₁
  exact h₁.symm

private theorem normalized_polarBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖polarBase r θ‖⁻¹ • polarBase r θ = polarRadial θ := by
  rw [norm_polarBase r θ hr]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  ext <;> simp [polarBase, polarRadial, polarCoord_symm_apply, ne_of_gt hr]

theorem radial_reading (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    mvfderiv I u (circlePoint D hRr hr θ) (radialTangent D (circleBase hRr hr θ)) =
      fderiv ℝ (pullback D u) (polarBase r θ) (polarRadial θ) := by
  unfold circlePoint
  rw [radialTangent, mvfderiv_tangentFrame D hu]
  change fderiv ℝ (pullback D u) (polarBase r θ) (‖polarBase r θ‖⁻¹ • polarBase r θ) = _
  rw [normalized_polarBase (zero_lt_one.trans hr)]

theorem angular_reading (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    mvfderiv I u (circlePoint D hRr hr θ) (angularTangent D (circleBase hRr hr θ)) =
      fderiv ℝ (pullback D u) (polarBase r θ) (polarAngular r θ) := by
  unfold circlePoint
  rw [angularTangent, mvfderiv_tangentFrame D hu]
  change fderiv ℝ (pullback D u) (polarBase r θ) (quarterTurn (polarBase r θ)) = _
  rw [quarterTurn_polarBase]

/-- The actual radial covector reading differentiates the polar scalar
pullback in physical radius. -/
theorem hasDerivAt_radial (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    HasDerivAt (fun s ↦ pullback D u (polarBase s θ))
      (mvfderiv I u (circlePoint D hRr hr θ) (radialTangent D (circleBase hRr hr θ))) r := by
  rw [radial_reading D hu]
  exact hasDerivAt_polarHeight_radial
    ((contDiffAt_pullback D hu (circleBase hRr hr θ)).differentiableAt one_ne_zero).hasFDerivAt

/-- The actual angular covector reading differentiates the polar scalar
pullback in its original angle. -/
theorem hasDerivAt_angular (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    HasDerivAt (fun t ↦ pullback D u (polarBase r t))
      (mvfderiv I u (circlePoint D hRr hr θ) (angularTangent D (circleBase hRr hr θ))) θ := by
  rw [angular_reading D hu]
  have hf := ((contDiffAt_pullback D hu (circleBase hRr hr θ)).differentiableAt one_ne_zero).hasFDerivAt
  exact hf.comp_hasDerivAt θ (hasDerivAt_polarBase_angular r θ)

end SteklovLean.RegularEndClassicalPullback

/-- info: 'SteklovLean.RegularEndClassicalPullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.pullback

/-- info: 'SteklovLean.RegularEndClassicalPullback.pullback_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.pullback_chart

/-- info: 'SteklovLean.RegularEndClassicalPullback.contDiffAt_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.contDiffAt_pullback

/-- info: 'SteklovLean.RegularEndClassicalPullback.mvfderiv_tangentFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.mvfderiv_tangentFrame

/-- info: 'SteklovLean.RegularEndClassicalPullback.radial_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.radial_reading

/-- info: 'SteklovLean.RegularEndClassicalPullback.angular_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.angular_reading

/-- info: 'SteklovLean.RegularEndClassicalPullback.hasDerivAt_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.hasDerivAt_radial

/-- info: 'SteklovLean.RegularEndClassicalPullback.hasDerivAt_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalPullback.hasDerivAt_angular
