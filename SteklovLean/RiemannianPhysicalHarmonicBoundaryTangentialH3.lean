module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy
public import SteklovLean.HalfSpaceUniformEnergyTangentialDerivative
public import SteklovLean.HalfSpaceMixedWeakBridge
public import SteklovLean.HalfSpaceInteriorApproxFirstDerivative

@[expose] public section

/-!
# Tangential boundary third derivatives from physical harmonicity

The geometric boundary energy estimate is converted into actual local weak
derivatives of the tangential Hessian row.  Compact support needed for the
`L¹` compactness argument is recovered from the already available support of
the odd extension; it is not an additional analytic hypothesis.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialH3

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletOddExtension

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
local notation "q" => Homeomorph.symm T
local notation "ν" => volume.restrict upperHalfPlane

private theorem tangentialHessian_integrable
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (i : Fin 2) : Integrable (h 1 i) ν := by
  have hνK : ν K₀ < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_le_self K₀)
      (hK₀.measure_lt_top (μ := (volume : Measure CoordinatePlane)))
  letI : IsFiniteMeasure
      ((volume.restrict upperHalfPlane).restrict K₀) :=
    isFiniteMeasure_restrict.mpr hνK.ne
  have hlocal : IntegrableOn (h 1 i) K₀ ν :=
    ((base.second_memLp 1 i).restrict K₀).integrable (by norm_num)
  have hind : Integrable (K₀.indicator (h 1 i)) ν :=
    hlocal.integrable_indicator hK₀.measurableSet
  apply hind.congr
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane,
    ae_restrict_of_ae hz₀] with x hx hzero
  by_cases hxK : x ∈ K₀
  · simp [hxK]
  · have hext : oddExtendFirst (fun k ↦ h 1 k) i x = h 1 i x := by
      exact oddJetExtension_of_mem_upper _ _ hx
    have hz := (hzero hxK).2 i
    simp only [indicator_of_notMem hxK]
    rw [← hext, hz]

/-- A physical weak harmonic covector gives both tangential weak derivatives
of the Hessian row `h 1 i` on a common closed half-ball around the chosen
boundary point.  These are the two directly estimated third derivatives in
the boundary `H² → H³` gain. -/
theorem exists_local_tangential_third_derivatives
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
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
    (∀ x ∈ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ r N : ℝ, 0 < r ∧ 0 < N ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
            MemLp (H i) 2 ((ν).restrict (Metric.closedBall (T z) r)) ∧
            (∫ x in Metric.closedBall (T z) r, (H i x) ^ 2 ∂ν) ≤ N ∧
            (∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ →
                HasCompactSupport φ →
                tsupport φ ⊆ Metric.closedBall (T z) r →
                IntegrableOn (fun x ↦ H i x * φ x)
                  (Metric.closedBall (T z) r) ν ∧
                IntegrableOn
                  (fun x ↦ h 1 i x * fderiv ℝ φ x (coordinateAxis 1))
                  (Metric.closedBall (T z) r) ν ∧
                (∫ x in Metric.closedBall (T z) r, H i x * φ x ∂ν) =
                  -(∫ x in Metric.closedBall (T z) r,
                    h 1 i x * fderiv ℝ φ x (coordinateAxis 1) ∂ν)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (h 1 i) (H i) (coordinateAxis 1)
              (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (h 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) := by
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
  obtain ⟨η, δ, N, hη, hηc, hηone, hδ, hN, hbound⟩ :=
    RiemannianPhysicalHarmonicBoundaryEnergy.exists_localized_uniform_of_physical_harmonicity
      e c z metric hz hzb base hvalue hK₀ hz₀ G Hweak hgeq
  obtain ⟨r, hr, _hplateau, H, hH⟩ :=
    HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives
      η (hη.of_le (by norm_num)) hηc (T z) hηone (fun i ↦ h 1 i)
      (fun i ↦ base.second_memLp 1 i)
      (fun i ↦ tangentialHessian_integrable base hK₀ hz₀ i)
      δ N hδ hN.le (fun s hs ↦ (hbound s hs).2)
  let U := Metric.closedBall (T z) r ∩ openUpperHalfPlane
  have hthird (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (h 1 i) (H i) (coordinateAxis 1) U :=
    HalfSpaceMixedWeakBridge.interior (coordinateAxis 1)
      ((base.second_memLp 1 i).restrict (Metric.closedBall (T z) r))
      (hH i).1
      (fun φ hφ hφc hφs ↦ ((hH i).2.2 φ hφ hφc hφs).2.2)
  have hrow (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (g 1) (h 1 i) (coordinateAxis i) U :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox base 1) i).restrict
        inter_subset_right
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0) U :=
    WeakMixedDerivativeRecovery.recover volume (hrow 0) (hrow 1) (hthird 0)
  refine ⟨r, N, hr, hN, H, ?_, hmixed⟩
  intro i
  exact ⟨(hH i).1, (hH i).2.1, (hH i).2.2, hthird i⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialH3

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialH3.exists_local_tangential_third_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialH3.exists_local_tangential_third_derivatives

end AxiomCheck
