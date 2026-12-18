module

public import SteklovLean.RegularEndRadialCoarea

@[expose] public section

/-! # The old weak Green density as a radial average of physical cut flux
The outward flux order is v*du(nu)-u*dv(nu), as in the pinned article.
The decreasing cutoff supplies the opposite sign. Only weighted cut
integrability is concluded; no division by a possibly zero cutoff is used.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
namespace SteklovLean.RegularEndRadialFlux
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndFramedConstruction RegularEndPhysicalArea RegularEndCoordinateGrowth
open RegularEndCoordinateLiteralIntegrability RegularEndSectionConormal
open RegularEndRadialProduct RegularEndRadialCoarea RegularEndRadialAreaGreen
open CutoffInfinity.Witness

/-- Radial coefficient of the outward flux in the original cutoff identity. -/
def radialWeight (n : ℕ) (r : ℝ) : ℝ :=
  -deriv (psiB : ℝ → ℝ) (Real.log r / ((n : ℝ) + 1)) / (((n : ℝ) + 1) * r)

/-- The corresponding coefficient in the exact logarithmic radial integral. -/
def logWeight (n : ℕ) (t : ℝ) : ℝ :=
  -deriv (psiB : ℝ → ℝ) (t / ((n : ℝ) + 1)) / ((n : ℝ) + 1)

/-- The actual radial Jacobian cancels the radius denominator, preserving the flux sign. -/
theorem exp_mul_radialWeight (n : ℕ) (t : ℝ) :
    Real.exp t * radialWeight n (Real.exp t) = logWeight n t := by
  unfold radialWeight logWeight
  rw [Real.log_exp]
  field_simp

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]

/-- The genuine outward conormal flux density of the original function and covector representatives. -/
def fluxDensity (D : ExteriorRegularGraphEnd F) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  fv p * du p (outwardConormal D p) - fu p * dv p (outwardConormal D p)

/-- The actual original radial coefficient times the outward flux density. -/
def weightedFlux (D : ExteriorRegularGraphEnd F) (n : ℕ) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  radialWeight n (frameRadius D p) * fluxDensity D fu fv du dv p

/-- The previous Green area density is exactly the radius-gradient-weighted original flux function. -/
theorem radiusWeighted_weightedFlux (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (n : ℕ) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    radiusWeighted D hRS (weightedFlux D n fu fv du dv) p =
      cylinderDensity D hRS n fu fv du dv p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [cylinderDensity_eq_conormal]
  dsimp only [radiusWeighted, weightedFlux, fluxDensity]
  rw [radialWeight, frameRadius_cylinderPoint, Real.log_exp]
  simp only [smul_eq_mul]
  ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The integral of the original outward flux over the complete actual radius section. -/
def cutFlux (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (t : RadialDomain (framedDatum D hRS).R) : ℝ :=
  ∫ p, fluxDensity D fu fv du dv p ∂cutMeasure D hRS t

/-- The radial coefficient is constant on the physical section, including when it vanishes. -/
theorem integral_weightedFlux (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (n : ℕ) (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (t : RadialDomain (framedDatum D hRS).R) :
    Real.exp t.1 * (∫ p, weightedFlux D n fu fv du dv p ∂cutMeasure D hRS t) =
      logWeight n t.1 * cutFlux D hRS fu fv du dv t := by
  change Real.exp t.1 • (∫ p, radialWeight n (frameRadius D p) •
    fluxDensity D fu fv du dv p ∂cutMeasure D hRS t) = _
  rw [integral_cut_radius_smul, smul_smul, exp_mul_radialWeight]
  rfl

/-- Integrable original Green area density gives a radial physical-flux identity and weighted cut integrability. -/
theorem cylinderDensity_coarea (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (n : ℕ) (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) :
    let Q := framedDatum D hRS
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    Integrable (cylinderDensity D hRS n fu fv du dv)
      (positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f) →
    (∀ᵐ t ∂radialMeasure Q.R, Integrable
      (fun p ↦ logWeight n t.1 * fluxDensity D fu fv du dv p) (cutMeasure D hRS t)) ∧
    Integrable (fun t ↦ logWeight n t.1 * cutFlux D hRS fu fv du dv t) (radialMeasure Q.R) ∧
    (∫ p, cylinderDensity D hRS n fu fv du dv p ∂positiveLiteralGraphGeometricAreaMeasure Q.hR Q.f) =
      ∫ t, logWeight n t.1 * cutFlux D hRS fu fv du dv t ∂radialMeasure Q.R := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hu
  have heq : radiusWeighted D hRS (weightedFlux D n fu fv du dv) =
      cylinderDensity D hRS n fu fv du dv := funext (radiusWeighted_weightedFlux D hRS n fu fv du dv)
  have hw : Integrable (radiusWeighted D hRS (weightedFlux D n fu fv du dv))
      (positiveLiteralGraphGeometricAreaMeasure (framedDatum D hRS).hR (framedDatum D hRS).f) := by
    rw [heq]
    exact hu
  obtain ⟨hae, hi, he⟩ := coarea D hRS (weightedFlux D n fu fv du dv) hw
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with t ht
    have h := ht.const_mul (Real.exp t.1)
    apply h.congr
    filter_upwards [ae_cut_radius D hRS t] with p hp
    dsimp only [weightedFlux]
    rw [hp, ← mul_assoc, exp_mul_radialWeight]
  · exact hi.congr (Filter.Eventually.of_forall (integral_weightedFlux D hRS n fu fv du dv))
  · rw [heq] at he
    exact he.trans (integral_congr_ae
      (Filter.Eventually.of_forall (integral_weightedFlux D hRS n fu fv du dv)))

end SteklovLean.RegularEndRadialFlux

/-- info: 'SteklovLean.RegularEndRadialFlux.radialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.radialWeight

/-- info: 'SteklovLean.RegularEndRadialFlux.logWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.logWeight

/-- info: 'SteklovLean.RegularEndRadialFlux.exp_mul_radialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.exp_mul_radialWeight

/-- info: 'SteklovLean.RegularEndRadialFlux.fluxDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.fluxDensity

/-- info: 'SteklovLean.RegularEndRadialFlux.weightedFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.weightedFlux

/-- info: 'SteklovLean.RegularEndRadialFlux.radiusWeighted_weightedFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.radiusWeighted_weightedFlux

/-- info: 'SteklovLean.RegularEndRadialFlux.cutFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.cutFlux

/-- info: 'SteklovLean.RegularEndRadialFlux.integral_weightedFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.integral_weightedFlux

/-- info: 'SteklovLean.RegularEndRadialFlux.cylinderDensity_coarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialFlux.cylinderDensity_coarea
