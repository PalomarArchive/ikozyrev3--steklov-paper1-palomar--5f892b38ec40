module

public import SteklovLean.HalfSpaceUpperGreenRetainedEquation
public import SteklovLean.RiemannianCenteredLocalizedBoundaryEquation
public import SteklovLean.RiemannianCenteredSmoothFluxCoefficients
public import SteklovLean.HalfSpaceBoundaryH3FiniteJet
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceLocalEquationNormalInversion
public import SteklovLean.RiemannianCenteredFluxRegularity

@[expose] public section

/-!
# Retained equation for a geometric boundary jet

This file connects the physical Green identity in a centered boundary chart
to the reflected whole-plane `H²` state used by the variable-coefficient
bootstrap.  The reflected state therefore retains the genuine Riemannian
zero-source equation; it is not merely an abstract Sobolev extension.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set
open scoped ContDiff Manifold

namespace SteklovLean.RiemannianBoundaryJetRetainedEquation

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceLocalEquationNormalInversion
open VariableEllipticWeakJetState VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- A full-plane smooth cutoff can cross the seam while its physical-side
support remains inside the half-ball on which the one-sided jet is known.
The returned open-upper core is a genuine plateau of that cutoff. -/
theorem exists_boundaryReflectionCutoff (p : CoordinatePlane) {r : ℝ}
    (hr : 0 < r) :
    ∃ (chi : CoordinatePlane → ℝ) (U : Set CoordinatePlane),
      ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ∩ openUpperHalfPlane ⊆
        Metric.ball p (r / 4) ∩ openUpperHalfPlane ∧
      U = Metric.ball p (r / 16) ∩ openUpperHalfPlane ∧
      U ⊆ openUpperHalfPlane ∧
      ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
  obtain ⟨chi, _D, hchi, hchic, hchis, hchione, _hbound, _hD, _hderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_closedBall (x := p) (r := r / 16))
      Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : r / 16 < r / 8))
  refine ⟨chi, Metric.ball p (r / 16) ∩ openUpperHalfPlane,
    hchi, hchic, ?_, rfl, inter_subset_right, ?_⟩
  · rintro x ⟨hx, hxu⟩
    exact ⟨Metric.ball_subset_ball (by linarith : r / 8 ≤ r / 4)
      (hchis hx), hxu⟩
  · intro x hx
    exact hchione x (Metric.ball_subset_closedBall hx.1)

/-- The reflection cutoff may be chosen with its retained open-upper plateau
inside any prescribed open coefficient plateau containing the seam point. -/
theorem exists_boundaryReflectionCutoffIn (p : CoordinatePlane) {r : ℝ}
    (hr : 0 < r) {W : Set CoordinatePlane} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ (chi : CoordinatePlane → ℝ) (U V : Set CoordinatePlane),
      ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ∩ openUpperHalfPlane ⊆
        Metric.ball p (r / 4) ∩ openUpperHalfPlane ∧
      IsOpen U ∧ U ⊆ openUpperHalfPlane ∧ U ⊆ W ∧
      IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ V ∩ openUpperHalfPlane ⊆ U ∧
      ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
  obtain ⟨epsilon, hepsilon, hballW⟩ := Metric.isOpen_iff.mp hW p hpW
  let s := min r epsilon
  have hs : 0 < s := lt_min hr hepsilon
  obtain ⟨chi, U, hchi, hchic, hchiU, hU, hUupper, hplateau⟩ :=
    exists_boundaryReflectionCutoff p hs
  have hUopen : IsOpen U := by
    rw [hU]
    exact Metric.isOpen_ball.inter HalfSpaceWithinApprox.isOpen_upper
  let V := Metric.ball p (s / 16)
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hpV : p ∈ V := by
    rw [Metric.mem_ball]
    simpa only [dist_self] using (show 0 < s / 16 by positivity)
  have hVW : V ⊆ W := by
    intro x hx
    apply hballW
    apply Metric.ball_subset_ball (show s / 16 ≤ epsilon by
      dsimp only [s]
      nlinarith [min_le_right r epsilon])
    exact hx
  have hVupper : V ∩ openUpperHalfPlane ⊆ U := by
    intro x hx
    rw [hU]
    exact hx
  refine ⟨chi, U, V, hchi, hchic, ?_, hUopen, hUupper, ?_,
    hVopen, hpV, hVW, hVupper, hplateau⟩
  · rintro x ⟨hx, hxu⟩
    have hsr : s / 4 ≤ r / 4 := by
      dsimp only [s]
      linarith [min_le_left r epsilon]
    exact ⟨Metric.ball_subset_ball hsr (hchiU ⟨hx, hxu⟩).1, hxu⟩
  · intro x hx
    rw [hU] at hx
    exact hVW hx.1

/-- A one-sided depth-three jet and a genuinely local homogeneous Green
identity suffice to construct the retained reflected root equation.  This is
the localization-friendly form: a globally sourced Poisson solution may use
it whenever its source vanishes on the selected boundary neighborhood. -/
def ofLocalHomogeneousBoundaryJet
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsis : tsupport psi ∩ range I ⊆ (extChartAt I c).target)
    {V U : Set CoordinatePlane}
    (hUopen : IsOpen U) (hUupper : U ⊆ openUpperHalfPlane)
    (hchart : ∀ y ∈ range I, T y ∈ U →
      y ∈ (extChartAt I c).target)
    (hpsione : ∀ x ∈ U, psi ((T).symm x) = 1)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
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
    (∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
        ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi)
            g i x * fderiv ℝ φ x (coordinateAxis i)) = 0) →
      NormalInvertedEquation (Basis.finTwoProd ℝ)
        (pairCoefficient
          (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi))
        (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          [] (by norm_num)))
        (pairToArrow.symm '' U) := by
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
  intro Hlocal
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi
  apply NormalInvertedEquation.ofRetained
  · apply localEquationFirstJetZeroOfUpperIdentity data chi hchi hchic hchiV
      [] (by norm_num) a hUupper hplateau
    · intro i j
      exact (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z hzb hpsi hpsis i j).continuousOn.mono
          (hUupper.trans HalfSpaceWithinApprox.open_upper_subset)
    · intro phi hphi hphic hphiU
      have hzero : ∀ t : ℝ, phi (boundaryPoint t) = 0 := by
        intro t
        apply image_eq_zero_of_notMem_tsupport
        intro ht
        have htupper := hUupper (hphiU ht)
        change 0 < (boundaryPoint t) 0 at htupper
        simp [boundaryPoint] at htupper
      simpa only [a, boundaryJet] using
        Hlocal phi hphi hphic hzero
          (fun x hx ↦ hphiU hx.1)
  · exact pairToArrow.symm.isOpenMap U hUopen
  · intro i j
    change ContDiffOn ℝ 1 ((a i j) ∘ pairToArrow)
      (pairToArrow.symm '' U)
    apply ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z hzb hpsi hpsis i j).of_le (by norm_num)).comp
        pairToArrow.contDiff.contDiffOn
    rintro x ⟨y, hy, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset (hUupper hy)
  · rintro x ⟨y, hy, rfl⟩
    change RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z psi 0 0 (pairToArrow (pairToArrow.symm y)) ≠ 0
    rw [pairToArrow.apply_symm_apply]
    rw [RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (hpsione y hy) 0 0]
    have hyrange := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z hzb (HalfSpaceWithinApprox.open_upper_subset (hUupper hy))
    have hytarget : (T).symm y ∈ (extChartAt I c).target := by
      apply hchart ((T).symm y) hyrange
      simpa using hy
    exact (RiemannianCenteredFluxRegularity.diagonal_pos
      e c z 0 hytarget).ne'

/-- A compactly sourced physical field whose source vanishes on the selected
coefficient plateau produces the same retained zero-source root equation. -/
def ofLocalSourceZeroBoundaryJet
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi)
    (hpsis : tsupport psi ∩ range I ⊆ (extChartAt I c).target)
    (W : Set CoordinatePlane)
    (hchart : ∀ y ∈ range I, T y ∈ W → y ∈ (extChartAt I c).target)
    (hpsione : ∀ x ∈ W, psi ((T).symm x) = 1)
    {V U : Set CoordinatePlane}
    (hUopen : IsOpen U)
    (hUupper : U ⊆ openUpperHalfPlane) (hUW : U ⊆ W)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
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
    (∀ x ∈ W ∩ upperHalfPlane,
      (Ksource.indicator rho) ((extChartAt I c).symm ((T).symm x)) = 0) →
    (∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j ((T).symm x)) →
    NormalInvertedEquation (Basis.finTwoProd ℝ)
      (pairCoefficient
        (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi))
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        [] (by norm_num)))
      (pairToArrow.symm '' U) := by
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
  intro G hrho Hweak hsourcezero hgeq
  apply ofLocalHomogeneousBoundaryJet e c z metric hzb psi hpsi hpsis
    hUopen hUupper
    (fun y hy hyU ↦ hchart y hy (hUW hyU))
    (fun x hx ↦ hpsione x (hUW hx))
    H N P data chi hchi hchic hchiV hplateau
  intro phi hphi hphic hzero hphiU
  exact RiemannianCenteredLocalizedBoundaryEquation.homogeneous_of_local_source_zero
    e c z metric hzb Ksource hKsource rho base psi hpsi hpsic hpsis W
      hchart hpsione G hrho Hweak hsourcezero hgeq phi hphi hphic hzero
        (fun x hx ↦ hUW (hphiU hx))

/-- A physical harmonic field, its genuine depth-three one-sided boundary
jet, and a seam-crossing plateau cutoff determine a reflected whole-plane
state carrying the original Riemannian divergence equation with zero source.

The equation is retained on any open-upper domain `U` contained in the
physical coefficient plateau `W`. -/
def ofPhysicalHarmonicBoundaryJet
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi)
    (hpsis : tsupport psi ∩ range I ⊆ (extChartAt I c).target)
    (W : Set CoordinatePlane)
    (hchart : ∀ y ∈ range I, T y ∈ W → y ∈ (extChartAt I c).target)
    (hpsione : ∀ x ∈ W, psi ((T).symm x) = 1)
    {V U : Set CoordinatePlane}
    (hUopen : IsOpen U)
    (hUupper : U ⊆ openUpperHalfPlane) (hUW : U ⊆ W)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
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
    (∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j ((T).symm x)) →
    NormalInvertedEquation (Basis.finTwoProd ℝ)
      (pairCoefficient
        (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi))
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        [] (by norm_num)))
      (pairToArrow.symm '' U) := by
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
  apply ofLocalHomogeneousBoundaryJet e c z metric hzb psi hpsi hpsis
    hUopen hUupper
    (fun y hy hyU ↦ hchart y hy (hUW hyU))
    (fun x hx ↦ hpsione x (hUW hx))
    H N P data chi hchi hchic hchiV hplateau
  intro phi hphi hphic hzero hphiU
  exact RiemannianCenteredLocalizedBoundaryEquation.homogeneous
    e c z metric hzb base psi hpsi hpsic hpsis W hchart hpsione
      G Hweak hgeq phi hphi hphic hzero
      (fun x hx ↦ hUW (hphiU hx))

end SteklovLean.RiemannianBoundaryJetRetainedEquation

section AxiomCheck

/-- info: 'SteklovLean.RiemannianBoundaryJetRetainedEquation.exists_boundaryReflectionCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryJetRetainedEquation.exists_boundaryReflectionCutoff

/-- info: 'SteklovLean.RiemannianBoundaryJetRetainedEquation.exists_boundaryReflectionCutoffIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryJetRetainedEquation.exists_boundaryReflectionCutoffIn

/-- info: 'SteklovLean.RiemannianBoundaryJetRetainedEquation.ofLocalHomogeneousBoundaryJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryJetRetainedEquation.ofLocalHomogeneousBoundaryJet

/-- info: 'SteklovLean.RiemannianBoundaryJetRetainedEquation.ofLocalSourceZeroBoundaryJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryJetRetainedEquation.ofLocalSourceZeroBoundaryJet

/-- info: 'SteklovLean.RiemannianBoundaryJetRetainedEquation.ofPhysicalHarmonicBoundaryJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryJetRetainedEquation.ofPhysicalHarmonicBoundaryJet

end AxiomCheck
