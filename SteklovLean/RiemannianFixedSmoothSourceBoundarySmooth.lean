module

public import SteklovLean.FixedHessianZeroTraceApprox
public import SteklovLean.RiemannianBoundarySmoothRepresentative
public import SteklovLean.RiemannianPhysicalSmoothSourceBoundarySmooth

@[expose] public section

/-! # Boundary smooth representatives with arbitrary smooth Poisson loads

The solver's actual fixed-Hessian and zero-trace packet constructs the
finite approximation and sourced bootstrap internally. The load need not
vanish near the boundary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionSobolev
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
an actual smooth coordinate representative for any smooth physical load.
No approximation, third derivative, or bootstrap root is assumed. -/
theorem exists_local_smooth_zero_boundary
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (hrhos : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) (hrhoK : Function.support rho ⊆ Ksource)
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
  obtain ⟨r, O, hO, hzO, hr, hroot, hsmooth⟩ :=
    RiemannianPhysicalSmoothSourceBoundarySmooth.exists_smooth_germ e c z
      metric hz hzb Ksource hKsource rho hrhos hrhoK U hU hzU base hvalue hK
      hsupport G hrho Hweak (fun x hx _ j ↦ hgradient x hx j)
  refine ⟨U, w, hU, hzU, hw, hwc, hlocal, hboundary, ?_⟩
  let A := affine planeEquiv 0
  let B : E → EuclideanPlane := fun y ↦ A (T y)
  have hA : ContDiff ℝ ∞ A :=
    planeEquiv.contDiff.add contDiff_const
  have hT : ContDiff ℝ ∞ T :=
    (coordinateFrame e).contDiff.add contDiff_const
  have hB : ContDiff ℝ ∞ B := hA.comp hT
  have hBmap : MapsTo B (range I) euclideanUpperHalfPlane := by
    intro y hy
    apply affine_planeEquiv_mem_euclideanUpper
    exact HalfSpaceEnergyLift.center_mem_upper e z hzb hy
  have hcenteredContinuous : Continuous (fun y ↦ w (A.symm y)) :=
    hw.comp A.symm.continuous
  have heq : Set.EqOn (fun y ↦ w (A.symm y)) r
      (O ∩ euclideanUpperHalfPlane) :=
    Measure.eqOn_of_ae_eq hroot hcenteredContinuous.continuousOn
      hr.continuousOn (open_inter_upper_subset_closure_interior hO)
  have hsmoothPull : ContDiffWithinAt ℝ ∞ (r ∘ B) (range I) z :=
    hsmooth.comp z hB.contDiffWithinAt hBmap
  apply hsmoothPull.congr_of_eventuallyEq
  · have hzBO : z ∈ B ⁻¹' O := by
      change B z ∈ O
      exact hzO
    have hBO : ∀ᶠ y in nhdsWithin z (range I), B y ∈ O :=
      Filter.Eventually.filter_mono inf_le_left
        ((hO.preimage hB.continuous).mem_nhds hzBO)
    filter_upwards [hBO, self_mem_nhdsWithin] with y hyO hyRange
    have hyUpper : B y ∈ euclideanUpperHalfPlane := hBmap hyRange
    have heqY := heq ⟨hyO, hyUpper⟩
    change w (T y) = r (B y)
    simpa only [B, A, Homeomorph.symm_apply_apply] using heqY
  · have hzRange : z ∈ range I := by
      have hzb := hzb
      rw [(ModelWithCorners.isClosed_range I).frontier_eq] at hzb
      exact hzb.1
    have hzUpper : B z ∈ euclideanUpperHalfPlane := hBmap hzRange
    have heqZ := heq ⟨hzO, hzUpper⟩
    change w (T z) = r (B z)
    simpa only [B, A, Homeomorph.symm_apply_apply] using heqZ

/-- The continuous physical representative of the weak field is smooth at
any boundary point with a smooth load and the solver's local H² packet. -/
theorem contMDiffAt_continuous_representative
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (hrhos : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) (hrhoK : Function.support rho ⊆ Ksource)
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
      rho hrhos hrhoK f G hrho Hweak hpacket
  exact RiemannianBoundarySmoothRepresentative.contMDiffAt_of_local_coordinate_germ
    e hu hfu c z hzb hz U w hU hzU hw hlocal hsmooth

end SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth

/-- info: 'SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth.exists_local_smooth_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth.exists_local_smooth_zero_boundary

/-- info: 'SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth.contMDiffAt_continuous_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth.contMDiffAt_continuous_representative
