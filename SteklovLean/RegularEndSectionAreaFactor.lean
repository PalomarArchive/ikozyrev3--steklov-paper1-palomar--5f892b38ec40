module

public import SteklovLean.RegularEndSectionMetric

@[expose] public section

/-! # Exact original area density times radius-gradient norm
The density of the already constructed geometric area measure is retained.
Its derivative factor equals the physical speed of the same cylinder slice,
with the logarithmic radial Jacobian exp(t) explicit.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.RegularEndSectionAreaFactor
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndGraph RegularEndCoordinateGrowth GraphInducedAreaBridge
open HuberOssermanGraphCarrier HuberOssermanBridge RegularEndFramedConstruction
open RegularEndSectionCurve RegularEndSectionCircle RegularEndSectionLength
open RegularEndSectionCylinder RegularEndSectionMetric

/-- The existing log-cylinder area density is exp(t) times its existing polar density. -/
theorem areaFactor_real_angle {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (t : Set.Ioi (Real.log R)) (θ : ℝ) :
    literalGraphCylinderNormalizedAreaFactor hR f (t, (θ : AddCircle (2 * Real.pi))) =
      Real.exp t.1 * polarGraphCoordinateAreaDensity f (Real.exp t.1) θ := by
  have hb : (exteriorBaseCylinderMap hR (t, (θ : AddCircle (2 * Real.pi))) :
      WithLp 2 (ℝ × ℝ)) = polarBase (Real.exp t.1) θ := by
    simp [exteriorBaseCylinderMap, cylinderPoleCoordCircle_coe, cylinderPoleCoord,
      polarBase, polarCoord_symm_apply, Complex.exp_re, Complex.exp_im]
  rw [literalGraphCylinderNormalizedAreaFactor, hb,
    polarGraphCoordinateAreaDensity_eq_r_mul_graphCartesianCoordinateAreaDensity f
      (Real.exp_nonneg _), two_mul, Real.exp_add]
  ring

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The constructed global extension has the original height differential on the open tail. -/
theorem framedDatum_fderiv (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (x : WithLp 2 (ℝ × ℝ)) (hx : S < ‖x‖) :
    fderiv ℝ (framedDatum D hRS).f x = fderiv ℝ D.f x := by
  have he : (framedDatum D hRS).f =ᶠ[𝓝 x] D.f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact framedDatum_height D hRS y hy.le
  exact he.fderiv_eq

variable [IsManifold I 2 M]

/-- The old actual area factor converts the original radius covector norm into true section speed. -/
theorem areaFactor_mul_radiusNorm_real_angle (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1)
    (θ : ℝ) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    literalGraphCylinderNormalizedAreaFactor Q.hR Q.f (t, (θ : AddCircle (2 * Real.pi))) *
      ‖mvfderiv I (frameRadius D)
        (circlePoint D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht) θ)‖ =
      Real.exp t.1 * sectionSpeed D (originalRadius_lt_exp D hRS t)
        (Real.one_lt_exp_iff.mpr ht) θ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  dsimp only
  have hx : S < ‖polarBase (Real.exp t.1) θ‖ := by
    rw [norm_polarBase _ _ (Real.exp_pos _)]
    exact (framedDatum_radius D hRS).symm.trans_lt
      ((Real.log_lt_iff_lt_exp (framedDatum D hRS).hR).mp t.2)
  rw [areaFactor_real_angle, polarGraphCoordinateAreaDensity, framedDatum_fderiv D hRS _ hx,
    mul_assoc, sqrt_polarGraphMetricDet_mul_radiusNorm]

/-- The exact factor holds on the same quotient-circle points used by the old physical area. -/
theorem areaFactor_mul_radiusNorm (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1)
    (θ : AddCircle (2 * Real.pi)) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    literalGraphCylinderNormalizedAreaFactor Q.hR Q.f (t, θ) *
      ‖mvfderiv I (frameRadius D) (cylinderSlice D hRS t ht θ)‖ =
      Real.exp t.1 * speedCircle D (originalRadius_lt_exp D hRS t)
        (Real.one_lt_exp_iff.mpr ht) θ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  rw [cylinderSlice_eq_sectionCircle, sectionCircle_coe, speedCircle_coe]
  exact areaFactor_mul_radiusNorm_real_angle D hRS t ht θ

end SteklovLean.RegularEndSectionAreaFactor

/-- info: 'SteklovLean.RegularEndSectionAreaFactor.areaFactor_real_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionAreaFactor.areaFactor_real_angle

/-- info: 'SteklovLean.RegularEndSectionAreaFactor.framedDatum_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionAreaFactor.framedDatum_fderiv

/-- info: 'SteklovLean.RegularEndSectionAreaFactor.areaFactor_mul_radiusNorm_real_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionAreaFactor.areaFactor_mul_radiusNorm_real_angle

/-- info: 'SteklovLean.RegularEndSectionAreaFactor.areaFactor_mul_radiusNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionAreaFactor.areaFactor_mul_radiusNorm
