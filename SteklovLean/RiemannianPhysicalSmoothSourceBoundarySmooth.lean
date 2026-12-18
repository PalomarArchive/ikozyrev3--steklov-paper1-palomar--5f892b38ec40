module

public import SteklovLean.RiemannianBoundaryReflectedSeed
public import SteklovLean.RiemannianBoundaryReferenceGeometry
public import SteklovLean.RiemannianPhysicalSmoothSourceBoundaryH3

@[expose] public section

/-!
# Smooth physical boundary germs for arbitrary smooth Poisson loads

Construct the finite H³ seed from the physical weak equation, reflect it,
initialize the sourced recursion and recover a smooth representative of the
original coordinate scalar. Neither a zero load germ nor a preassembled
bootstrap stage is a premise.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalSmoothSourceBoundarySmooth

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletOddExtension HalfSpaceFiniteReflectionSobolev
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState HalfSpaceUpperGreenRetainedEquation
open HalfSpacePairNormalGainTransport
open RiemannianPhysicalHarmonicBoundaryRetainedRoot
open RiemannianBoundaryJetRetainedEquation

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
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
local notation "q" => Homeomorph.symm T

/-- Smoothness up to the boundary from the actual sourced physical equation
and its H² Dirichlet representative. The source may be nonzero at the boundary. -/
theorem exists_smooth_germ
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (hrhos : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) (hrhoK : Function.support rho ⊆ Ksource)
    (O : Set CoordinatePlane) (hO : IsOpen O) (hzO : T z ∈ O)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᶠ[ae volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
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
    (∀ x ∈ O ∩ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ (r : EuclideanPlane → ℝ) (O' : Set EuclideanPlane),
      IsOpen O' ∧ (affine planeEquiv 0) (T z) ∈ O' ∧ Continuous r ∧
      (fun y ↦ f ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O' ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) (T z)) := by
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
  intro G hrho Hweak hgeq
  obtain ⟨geometry⟩ := exists_referenceGeometry e c z metric hz hzb
  let psi := geometry.coefficientCutoff
  let W := geometry.coefficientPlateau ∩ O
  have hW : IsOpen W := geometry.coefficientPlateau_open.inter hO
  have hpW : T z ∈ W :=
    ⟨geometry.coreCarrier_coefficientPlateau geometry.center_mem_coreCarrier, hzO⟩
  have hchart : ∀ y ∈ range I, T y ∈ W → y ∈ (extChartAt I c).target :=
    fun y hy hx ↦ geometry.coefficientPlateau_chart y hy hx.1
  have hpsione : ∀ x ∈ W, psi (q x) = 1 :=
    fun x hx ↦ geometry.coefficientPlateau_one x hx.1
  obtain ⟨radius, hradius, H, N, P, _symmetric, _hsymm, data⟩ :=
    RiemannianPhysicalSmoothSourceBoundaryH3.exists_local_boundaryJets
      e c z metric hz hzb Ksource hKsource rho hrhos hrhoK O hO hzO base hvalue
        hK₀ hz₀ G hrho Hweak hgeq
  obtain ⟨chi, U, V, hchi, hchic, hchiV, hU, hUupper, hUW,
      hV, hpV, _hVW, hVupper, hchione⟩ :=
    exists_boundaryReflectionCutoffIn (T z) hradius hW hpW
  let s := RiemannianCenteredSmoothLoad.load e c z psi rho
  have hs : ContDiffOn ℝ ∞ s upperHalfPlane :=
    RiemannianCenteredSmoothLoad.contDiffOn_load e c z rho hrhos hzb
      geometry.coefficientCutoff_smooth geometry.coefficientSupport_chart
  have hsc : HasCompactSupport s :=
    RiemannianCenteredSmoothLoad.hasCompactSupport_load e c z
      geometry.coefficientCutoff_compact rho
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient e c z psi
  have ha (i j : Fin 2) : ContinuousOn (a i j) U :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient e c z hzb
      geometry.coefficientCutoff_smooth geometry.coefficientSupport_chart i j).continuousOn.mono
      (fun _ hx ↦ HalfSpaceWithinApprox.open_upper_subset (hUupper hx))
  have hgeqW : ∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x) := by
    intro x hx j
    apply hgeq x ⟨hx.1.2, hx.2⟩
    apply hchart (q x)
      (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hzb hx.2)
    simpa only [Homeomorph.apply_symm_apply] using hx.1
  have hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x in upperHalfPlane, ∑ i, VariableEllipticWeakDivergence.flux a g i x *
        fderiv ℝ phi x (coordinateAxis i)) = ∫ x in upperHalfPlane, s x * phi x := by
    intro phi hphi hphic hphiU
    apply RiemannianCenteredLocalizedBoundaryEquation.sourced e c z metric hzb
      Ksource hKsource rho base psi geometry.coefficientCutoff_smooth
      geometry.coefficientCutoff_compact geometry.coefficientSupport_chart W
      hchart hpsione G hrho Hweak s
      (HalfSpaceWithinGreen.memLp_restrict_of_continuousOn
        HalfSpaceWithinGreen.isClosed_upper hs.continuousOn hsc 2)
      (fun x hx ↦ RiemannianCenteredSmoothLoad.density_eq_load e c z rho hrhoK
        (hpsione x hx.1)) hgeqW phi hphi hphic
    · intro t
      by_contra hnonzero
      have hmem := hUupper (hphiU (subset_tsupport _ hnonzero))
      change 0 < (boundaryPoint t) 0 at hmem
      simp [boundaryPoint] at hmem
    · exact fun x hx ↦ hUW (hphiU hx.1)
  obtain ⟨stage⟩ := BoundaryRegularityStage.exists_of_sourced_boundaryJet
    base hvalue data chi hchi hchic hchiV a hUupper hchione ha s hs hsc
      hequation hV hpV hVupper
  obtain ⟨r, O₁, hO₁, hpO₁, hr, hroot, hsmooth⟩ :=
    stage.exists_smooth_from_zero e c z geometry
  let A := affine planeEquiv 0
  let C := A '' V
  let O' := O₁ ∩ C
  have hC : IsOpen C := A.isOpenMap V hV
  have hpC : A (T z) ∈ C := ⟨T z, hpV, rfl⟩
  have hO' : IsOpen O' := hO₁.inter hC
  refine ⟨r, O', hO', ⟨hpO₁, hpC⟩, hr, ?_, hsmooth⟩
  have hsub : O' ∩ euclideanUpperHalfPlane ⊆ O₁ ∩ euclideanUpperHalfPlane :=
    fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  have hroot' := hroot.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hAq : Measure.QuasiMeasurePreserving A.symm
      (volume : Measure EuclideanPlane) (volume : Measure CoordinatePlane) := by
    refine ⟨A.symm.continuous.measurable, ?_⟩
    have hsymm : (A.symm : EuclideanPlane → CoordinatePlane) = affine planeEquiv.symm 0 := by
      funext y
      simp only [A, affine_symm_apply, affine_apply, sub_zero, add_zero]
    rw [hsymm, AffineHaarWeakTransport.map_affine
      (volume : Measure EuclideanPlane) (volume : Measure CoordinatePlane) planeEquiv.symm 0]
    exact Measure.smul_absolutelyContinuous
  have hstrict : ∀ᵐ y ∂(volume : Measure EuclideanPlane),
      A.symm y ∈ upperHalfPlane → A.symm y ∈ openUpperHalfPlane :=
    QuasiMeasurePreserving.ae hAq (upperHalfPlane_ae_eq_openUpperHalfPlane.mono (fun _ hx hu ↦ hx.mp hu))
  filter_upwards [hroot', ae_restrict_of_ae hstrict, ae_restrict_mem
    (hO'.measurableSet.inter measurableSet_euclideanUpperHalfPlane)] with y hy hyStrict hyO
  have hyV : A.symm y ∈ V := by
    rcases hyO.1.2 with ⟨x, hx, hxy⟩
    subst y
    simpa only [Homeomorph.symm_apply_apply] using hx
  have hyUpper := affine_planeEquiv_symm_mem_upper hyO.2
  have hyU := hVupper ⟨hyV, hyStrict hyUpper⟩
  have heq := ofLocalUpperWeakFiniteJet_eq_on_plateau data chi hchi hchic hchiV
    [] (by norm_num) hyUpper (hchione _ hyU)
  have hvalue' : (transportedState (pairState
      (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV [] (by norm_num)))).value
      (A.symm y) = f (A.symm y) := by
    rw [transportedState_pairState]
    exact heq.1
  exact hvalue'.symm.trans hy

end SteklovLean.RiemannianPhysicalSmoothSourceBoundarySmooth

/-- info: 'SteklovLean.RiemannianPhysicalSmoothSourceBoundarySmooth.exists_smooth_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSmoothSourceBoundarySmooth.exists_smooth_germ
