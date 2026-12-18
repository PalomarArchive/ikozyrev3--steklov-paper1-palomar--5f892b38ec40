module

public import SteklovLean.RiemannianCenteredBoundaryWeakEquation
public import SteklovLean.RiemannianCenteredSmoothFluxCoefficients
public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.HalfSpaceWithinFluxFirstApproximation
public import SteklovLean.HalfSpaceTestLocalization

@[expose] public section

/-!
# Sourced physical equation for the centered localized metric

The physical weak Poisson equation is transported to the closed half-plane
and then rewritten with the same compact intrinsic coefficient used by the
boundary difference-quotient estimate.  The metric is never extended across
the boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCenteredLocalizedBoundaryEquation

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier
open VariableEllipticWeakDivergence RiemannianChartFlux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "ν" => volume.restrict upperHalfPlane

/-- Transport a sourced physical weak equation to the localized centered
coefficient. The coordinate load is the physical source times the chart area
density on the test region; only its half-plane `L²` representative is needed.
No vanishing near the boundary or smooth extension across it is assumed. -/
theorem sourced
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (U : Set CoordinatePlane)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target)
    (hψone : ∀ x ∈ U, ψ ((T).symm x) = 1) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    MemLp ρ 2 ((Pointwise.riemannianMeasure I (b).addHaar b).restrict K) →
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) =
        ∫ p in K, ρ p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    ∀ (S : CoordinatePlane → ℝ), MemLp S 2 ν →
    (∀ x ∈ U ∩ upperHalfPlane,
      RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm x)) *
        (K.indicator ρ) ((extChartAt I c).symm ((T).symm x)) = S x) →
    (∀ x ∈ U ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j ((T).symm x)) →
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, S x * φ x := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G hρ Hweak S hS hsource hgeq φ hφ hφc hφzero hφU
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ
  let A : Fin 2 → CoordinatePlane → ℝ := fun i x ↦
    RiemannianWeakFluxL2.flux I b c G i ((T).symm x)
  let B : Fin 2 → CoordinatePlane → ℝ := fun i x ↦ flux a g i x
  let D := T '' (extChartAt I c).target
  have hac (i j : Fin 2) : HasCompactSupport (a i j) :=
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z hψc i j
  have has (i j : Fin 2) : ContDiffOn ℝ ∞ (a i j) upperHalfPlane :=
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z hz hψ hψs i j
  have hB (i : Fin 2) : MemLp (B i) 2 ν :=
    HalfSpaceWithinFluxFirstApproximation.flux_memLp_upper
      a g hac has base.first_memLp i
  have hD : MeasurableSet D :=
    (T).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_extChartAt_target c)
  have hDU : D ⊆ upperHalfPlane := by
    rintro _ ⟨y, hy, rfl⟩
    exact HalfSpaceEnergyLift.center_mem_upper e z hz
      (extChartAt_target_subset_range c hy)
  have hsD : tsupport φ ∩ upperHalfPlane ⊆ D := by
    intro x hx
    have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2
    refine ⟨(T).symm x, hchart _ hr ?_, (T).apply_symm_apply x⟩
    simpa only [Homeomorph.apply_symm_apply] using hφU hx
  have hphysical := RiemannianCenteredBoundaryWeakEquation.of_physical_solution
    e c z metricOne K hK ρ hz hρ G Hweak
      φ (hφ.of_le (by norm_num)).contDiffOn hφc hφzero
      (fun y hy hTy ↦ hchart y hy (hφU ⟨hTy,
        HalfSpaceEnergyLift.center_mem_upper e z hz hy⟩))
  dsimp only at hphysical
  have hrawSource : (∫ x in D,
      ∑ i : Fin 2, A i x * withinPartial φ i x) =
      ∫ x in D, RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm x)) *
          (K.indicator ρ) ((extChartAt I c).symm ((T).symm x)) * φ x := by
    calc
      (∫ x in D, ∑ i : Fin 2, A i x * withinPartial φ i x) =
          ∫ x in D, RiemannianChartArea.area I b c
              ((extChartAt I c).symm ((T).symm x)) *
            ∑ i : Fin 2, ∑ j : Fin 2,
              (chartGram I b c
                ((extChartAt I c).symm ((T).symm x)))⁻¹ i j *
              G ((extChartAt I c).symm ((T).symm x))
                (chartFrameFib I c
                  ((extChartAt I c).symm ((T).symm x)) (b j)) *
              withinPartial φ i x := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x ↦ by
              simpa only [A] using
                RiemannianWeakFluxL2.contraction I b c G ((T).symm x)
                  (fun i ↦ withinPartial φ i x)
      _ = ∫ x in D, RiemannianChartArea.area I b c
            ((extChartAt I c).symm ((T).symm x)) *
          (K.indicator ρ)
            ((extChartAt I c).symm ((T).symm x)) * φ x := hphysical.2.2
  have he (i : Fin 2) (x : CoordinatePlane)
      (hx : x ∈ tsupport φ ∩ upperHalfPlane) : A i x = B i x := by
    have hxU := hφU hx
    simp only [A, B, a, RiemannianWeakFluxL2.flux,
      RiemannianCenteredSmoothFluxCoefficients.coefficient,
      VariableEllipticWeakDivergence.flux, hψone x hxU,
      hgeq x ⟨hxU, hx.2⟩, one_mul]
  have H := HalfSpaceTestLocalization.equation
    (hφ.of_le (by norm_num)).contDiffOn hφc hD hDU hsD A B
      (fun x ↦ RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm x)) *
        (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) S
      he (fun x hx ↦ hsource x ⟨hφU hx, hx.2⟩) hB hS hrawSource
  have hd (i : Fin 2) : (fun x ↦ withinPartial φ i x) =ᵐ[ν]
      fun x ↦ fderiv ℝ φ x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((hφ.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  calc
    (∫ x in upperHalfPlane, ∑ i : Fin 2, flux a g i x *
        fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ∑ i : Fin 2, B i x * withinPartial φ i x := by
      apply integral_congr_ae
      filter_upwards [hd 0, hd 1] with x h0 h1
      simp only [Fin.sum_univ_two, B, h0, h1]
    _ = ∫ x in upperHalfPlane, S x * φ x := H.2.2

/-- A compactly sourced physical weak equation becomes the exact zero-source
equation for the localized centered coefficient whenever the source vanishes
on the coordinate region carrying the tests. -/
theorem homogeneous_of_local_source_zero
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (U : Set CoordinatePlane)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target)
    (hψone : ∀ x ∈ U, ψ ((T).symm x) = 1) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    MemLp ρ 2 ((Pointwise.riemannianMeasure I (b).addHaar b).restrict K) →
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) =
        ∫ p in K, ρ p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∀ x ∈ U ∩ upperHalfPlane,
      (K.indicator ρ) ((extChartAt I c).symm ((T).symm x)) = 0) →
    (∀ x ∈ U ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j ((T).symm x)) →
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) = 0 := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G hρ Hweak hsourcezero hgeq φ hφ hφc hφzero hφU
  have H := sourced e c z metric hz K hK ρ base ψ hψ hψc hψs
    U hchart hψone G hρ Hweak (fun _ ↦ 0) MemLp.zero
    (by intro x hx; rw [hsourcezero x hx, mul_zero])
    hgeq φ hφ hφc hφzero hφU
  simpa using H

theorem homogeneous
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (U : Set CoordinatePlane)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target)
    (hψone : ∀ x ∈ U, ψ ((T).symm x) = 1) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) = 0) →
    (∀ x ∈ U ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j ((T).symm x)) →
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) = 0 := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G Hweak hgeq
  apply homogeneous_of_local_source_zero e c z metric hz
    (∅ : Set M) isCompact_empty (fun _ ↦ 0) base ψ hψ hψc hψs
      U hchart hψone G
  · simp
  · intro v
    exact ⟨(Hweak v).1, by simpa using (Hweak v).2⟩
  · simp
  · exact hgeq

end SteklovLean.RiemannianCenteredLocalizedBoundaryEquation

/-- info: 'SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.homogeneous_of_local_source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.homogeneous_of_local_source_zero

/-- info: 'SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.homogeneous

/-- info: 'SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.sourced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredLocalizedBoundaryEquation.sourced
