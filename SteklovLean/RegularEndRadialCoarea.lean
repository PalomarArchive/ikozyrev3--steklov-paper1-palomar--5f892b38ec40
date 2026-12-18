module

public import SteklovLean.RegularEndRadialAreaFubini

@[expose] public section

/-! # Radial coarea on the original regular end
The integral weighted by the genuine radius-gradient norm for the existing
geometric area equals the radial integral of the previously constructed
physical section length. Integrability of almost every cut is derived.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
namespace SteklovLean.RegularEndRadialCoarea
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndFramedConstruction RegularEndPhysicalArea RegularEndCoordinateGrowth
open RegularEndCoordinateLiteralIntegrability RegularEndSectionLength RegularEndSectionCylinder
open RegularEndSectionAreaFactor RegularEndRadialProduct RegularEndRadialAreaFubini
open GraphInducedAreaBridge

def logParam {R : ℝ} (t : RadialDomain R) : Set.Ioi (Real.log R) :=
  ⟨t.1, (max_lt_iff.mp (show max (Real.log R) 0 < t.1 from t.2)).1⟩

theorem logParam_pos {R : ℝ} (t : RadialDomain R) : 0 < (logParam t).1 :=
  (max_lt_iff.mp (show max (Real.log R) 0 < t.1 from t.2)).2

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original surface function weighted by its true radius-gradient norm in the old area chart. -/
def radiusWeighted (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) (v : M → V)
    (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) : V :=
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  ‖mvfderiv I (frameRadius D) (cylinderPoint D hRS p)‖ • v (cylinderPoint D hRS p)

/-- The genuine area density and radius gradient give exp(t) times the actual angular length density. -/
theorem weightedDensity_radiusWeighted (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (v : M → V) (t : RadialDomain (framedDatum D hRS).R)
    (θ : AddCircle (2 * Real.pi)) :
    let Q := framedDatum D hRS
    weightedDensity Q.hR Q.f (radiusWeighted D hRS v) ((productEquiv Q.R).symm (t, θ)) =
      Real.exp t.1 • (speedCircle D (originalRadius_lt_exp D hRS (logParam t))
        (Real.one_lt_exp_iff.mpr (logParam_pos t)) θ •
          v (cylinderSlice D hRS (logParam t) (logParam_pos t) θ)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  change literalGraphCylinderNormalizedAreaFactor (framedDatum D hRS).hR
    (framedDatum D hRS).f (logParam t, θ) •
      (‖mvfderiv I (frameRadius D) (cylinderSlice D hRS (logParam t) (logParam_pos t) θ)‖ •
        v (cylinderSlice D hRS (logParam t) (logParam_pos t) θ)) = _
  rw [smul_smul, areaFactor_mul_radiusNorm, mul_smul]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The existing physical length measure of the complete original section at radius exp(t). -/
def cutMeasure (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (t : RadialDomain (framedDatum D hRS).R) : Measure M :=
  lengthMeasure D (originalRadius_lt_exp D hRS (logParam t))
    (Real.one_lt_exp_iff.mpr (logParam_pos t))

/-- The existing cut measure is concentrated on the actual original radius level. -/
theorem ae_cut_radius (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (t : RadialDomain (framedDatum D hRS).R) :
    ∀ᵐ p ∂cutMeasure D hRS t, frameRadius D p = Real.exp t.1 := by
  rw [cutMeasure, lengthMeasure]
  apply (measurableEmbedding_sectionCircle D _ _).ae_map_iff.mpr
  exact Filter.Eventually.of_forall (fun θ ↦
    (RegularEndSectionCircle.sectionCircle_mem_radiusSection D _ _ θ).2)

/-- A radial scalar can be evaluated at the true radius of the whole cut before integration. -/
theorem integral_cut_radius_smul (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (a : ℝ → ℝ) (v : M → V) (t : RadialDomain (framedDatum D hRS).R) :
    (∫ p, a (frameRadius D p) • v p ∂cutMeasure D hRS t) =
      a (Real.exp t.1) • (∫ p, v p ∂cutMeasure D hRS t) := by
  calc
    _ = ∫ p, a (Real.exp t.1) • v p ∂cutMeasure D hRS t :=
      integral_congr_ae ((ae_cut_radius D hRS t).mono fun p hp ↦ by rw [hp])
    _ = _ := integral_smul _ _

/-- Angular integrability obtained from area is exactly integrability for the actual cut length. -/
theorem integrable_cut_iff (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (v : M → V) (t : RadialDomain (framedDatum D hRS).R) :
    let Q := framedDatum D hRS
    Integrable (fun θ ↦ weightedDensity Q.hR Q.f (radiusWeighted D hRS v)
        ((productEquiv Q.R).symm (t, θ))) AddCircle.haarAddCircle ↔
      Integrable v (cutMeasure D hRS t) := by
  dsimp only
  simp_rw [weightedDensity_radiusWeighted]
  rw [integrable_fun_smul_iff (Real.exp_ne_zero _)]
  have h := integrable_lengthMeasure_cylinderSlice_iff D hRS (logParam t) (logParam_pos t) v
  rw [AddCircle.volume_eq_smul_haarAddCircle, integrable_smul_measure
    (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0) ENNReal.ofReal_ne_top] at h
  exact h.symm

/-- The true cut integral matches the same density-weighted angular integral, retaining 2*pi. -/
theorem integral_cut (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (v : M → V) (t : RadialDomain (framedDatum D hRS).R) :
    let Q := framedDatum D hRS
    Real.exp t.1 • (∫ p, v p ∂cutMeasure D hRS t) =
      (2 * Real.pi) • ∫ θ, weightedDensity Q.hR Q.f (radiusWeighted D hRS v)
        ((productEquiv Q.R).symm (t, θ)) ∂AddCircle.haarAddCircle := by
  dsimp only
  simp_rw [weightedDensity_radiusWeighted]
  rw [cutMeasure, integral_lengthMeasure_cylinderSlice, integral_smul]
  exact smul_comm _ _ _

/-- Actual radial coarea, including a.e. cut integrability and integrability of the radial integral. -/
theorem coarea (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) (v : M → V)
    (hv : Integrable (radiusWeighted D hRS v)
      (positiveLiteralGraphGeometricAreaMeasure (framedDatum D hRS).hR (framedDatum D hRS).f)) :
    let Q := framedDatum D hRS
    (∀ᵐ t ∂radialMeasure Q.R, Integrable v (cutMeasure D hRS t)) ∧
      Integrable (fun t ↦ Real.exp t.1 • (∫ p, v p ∂cutMeasure D hRS t)) (radialMeasure Q.R) ∧
        (∫ p, radiusWeighted D hRS v p ∂positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f) =
          ∫ t, Real.exp t.1 • (∫ p, v p ∂cutMeasure D hRS t) ∂radialMeasure Q.R := by
  let Q := framedDatum D hRS
  have hf : ContDiff ℝ 1 Q.f := Q.hf.of_le (by norm_num)
  have hae := integrable_area_slices Q.hR hf (radiusWeighted D hRS v) hv
  obtain ⟨hi, he⟩ := integral_area_slices Q.hR hf (radiusWeighted D hRS v) hv
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with t ht
    exact (integrable_cut_iff D hRS v t).mp ht
  · have h := hi.smul (2 * Real.pi)
    exact h.congr (Filter.Eventually.of_forall (fun t ↦ (integral_cut D hRS v t).symm))
  · refine he.trans ?_
    rw [← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t ↦ (integral_cut D hRS v t).symm)

end SteklovLean.RegularEndRadialCoarea

/-- info: 'SteklovLean.RegularEndRadialCoarea.radiusWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.radiusWeighted

/-- info: 'SteklovLean.RegularEndRadialCoarea.weightedDensity_radiusWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.weightedDensity_radiusWeighted

/-- info: 'SteklovLean.RegularEndRadialCoarea.cutMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.cutMeasure

/-- info: 'SteklovLean.RegularEndRadialCoarea.ae_cut_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.ae_cut_radius

/-- info: 'SteklovLean.RegularEndRadialCoarea.integral_cut_radius_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.integral_cut_radius_smul

/-- info: 'SteklovLean.RegularEndRadialCoarea.integrable_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.integrable_cut_iff

/-- info: 'SteklovLean.RegularEndRadialCoarea.integral_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.integral_cut

/-- info: 'SteklovLean.RegularEndRadialCoarea.coarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCoarea.coarea
