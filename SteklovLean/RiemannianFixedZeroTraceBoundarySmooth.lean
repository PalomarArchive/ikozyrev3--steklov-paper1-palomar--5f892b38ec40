module

public import SteklovLean.FixedHessianZeroTraceApprox
public import SteklovLean.RiemannianBoundarySmoothRepresentative

@[expose] public section

/-! # Boundary smooth representatives of locally homogeneous Poisson fields

The input is the actual local fixed-Hessian and zero-trace packet returned
by the Poisson solver. The compact continuous approximation and the complete
retained bootstrap root are constructed internally.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianFixedZeroTraceBoundarySmooth

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPhysicalHarmonicBoundaryRetainedRoot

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
local notation "q" => Homeomorph.symm T

/-- A weak Poisson field with a local H² packet and zero Dirichlet trace has
an actual smooth coordinate representative at a boundary point wherever the
physical load vanishes on a neighborhood. No approximation, third derivative,
or bootstrap root is assumed. -/
theorem exists_local_smooth_zero_boundary
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (hzero : rho =ᶠ[𝓝 ((extChartAt I c).symm z)] 0)
    (f : M → ℝ) :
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
    MemLp rho 2
      ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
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
        ∫ p in Ksource, rho p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∃ s : ℝ, 0 < s ∧
      OriginalCenteredFixedHessian.OnBall
        (fun x ↦ f ((extChartAt I c).symm (q x)))
        (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          I b c G i (q x)) (T z) s ∧
      OriginalRobinFixedH2Regularity.FirstTraceOn
        (fun x ↦ f ((extChartAt I c).symm (q x)))
        (fun _ ↦ 0) (T z) s) →
    ∃ (U : Set CoordinatePlane) (w : CoordinatePlane → ℝ),
      IsOpen U ∧ T z ∈ U ∧ Continuous w ∧ HasCompactSupport w ∧
      (∀ᵐ x ∂(volume : Measure CoordinatePlane),
        x ∈ U ∩ upperHalfPlane → w x = f ((extChartAt I c).symm (q x))) ∧
      (∀ y, y 0 = 0 → w y = 0) ∧
      ContDiffWithinAt ℝ ∞ (fun y : E ↦ w (T y)) (range I) z := by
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
  intro G hrho Hweak hpacket
  obtain ⟨s, hs, hH2, htrace⟩ := hpacket
  obtain ⟨U, w, g, h, base, hU, hzU, hw, hwc, hlocal,
    hgradient, hvalue, hboundary, K, hK, hsupport⟩ :=
    FixedHessianZeroTraceApprox.exists_local_continuous_zero_trace_approx hs hH2 htrace
  obtain ⟨O, hO, hzO, hOzero⟩ :=
    BoundaryEnergyLocalization.exists_open_centered_zero_germ e c z rho hz hzero
  have hsource : ∀ x ∈ (U ∩ O) ∩ upperHalfPlane,
      (Ksource.indicator rho) ((extChartAt I c).symm (q x)) = 0 := by
    intro x hx
    by_cases hmem : (extChartAt I c).symm (q x) ∈ Ksource
    · rw [indicator_of_mem hmem]
      exact hOzero x hx.1.2
    · exact indicator_of_notMem hmem rho
  obtain ⟨data⟩ := exists_root_of_local_source_zero e c z metric hz hzb
    Ksource hKsource rho (U ∩ O) (hU.inter hO) ⟨hzU, hzO⟩
    base hvalue hK hsupport G hrho Hweak hsource
    (fun x hx _ j ↦ hgradient x ⟨hx.1.1, hx.2⟩ j)
  exact ⟨U, w, hU, hzU, hw, hwc, hlocal, hboundary,
    data.contDiffWithinAt_infty_value_uncentered e c z hw⟩

/-- The continuous physical representative of the weak field is smooth at
any boundary point with a zero load germ and the solver's local H² packet. -/
theorem contMDiffAt_continuous_representative
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (hzero : rho =ᶠ[𝓝 ((extChartAt I c).symm z)] 0)
    (f : M → ℝ) :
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
    MemLp rho 2
      ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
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
        ∫ p in Ksource, rho p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∃ s : ℝ, 0 < s ∧
      OriginalCenteredFixedHessian.OnBall
        (fun x ↦ f ((extChartAt I c).symm (q x)))
        (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          I b c G i (q x)) (T z) s ∧
      OriginalRobinFixedH2Regularity.FirstTraceOn
        (fun x ↦ f ((extChartAt I c).symm (q x)))
        (fun _ ↦ 0) (T z) s) →
    ∀ u : M → ℝ, Continuous u →
      f =ᵐ[Pointwise.riemannianMeasure I (b).addHaar b] u →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u ((extChartAt I c).symm z) := by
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
  intro G hrho Hweak hpacket u hu hfu
  obtain ⟨U, w, hU, hzU, hw, _hwc, hlocal, _hboundary, hsmooth⟩ :=
    exists_local_smooth_zero_boundary e c z metric hz hzb Ksource hKsource
      rho hzero f G hrho Hweak hpacket
  exact RiemannianBoundarySmoothRepresentative.contMDiffAt_of_local_coordinate_germ
    e hu hfu c z hzb hz U w hU hzU hw hlocal hsmooth

end SteklovLean.RiemannianFixedZeroTraceBoundarySmooth

/-- info: 'SteklovLean.RiemannianFixedZeroTraceBoundarySmooth.exists_local_smooth_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceBoundarySmooth.exists_local_smooth_zero_boundary

/-- info: 'SteklovLean.RiemannianFixedZeroTraceBoundarySmooth.contMDiffAt_continuous_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceBoundarySmooth.contMDiffAt_continuous_representative
