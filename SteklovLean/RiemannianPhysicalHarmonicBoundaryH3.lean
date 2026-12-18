module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialH3
public import SteklovLean.RiemannianCenteredTangentialH3Closure
public import SteklovLean.RiemannianCenteredNormalH3Closure

@[expose] public section

/-!
# All boundary third derivatives from physical harmonicity

The localization witnesses used by the boundary energy estimate are retained
through two one-sided normal inversions.  The first closes `001`; normal
differentiation of the original equation and the second inversion close
`000`, together with the already extracted `011` and `111` components.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryH3

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation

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
  letI : IsFiniteMeasure ((volume.restrict upperHalfPlane).restrict K₀) :=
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
  · have hext : oddExtendFirst (fun k ↦ h 1 k) i x = h 1 i x :=
      oddJetExtension_of_mem_upper _ _ hx
    have hz := (hzero hxK).2 i
    simp only [indicator_of_notMem hxK]
    rw [← hext, hz]

/-- A sourced physical weak equation supplies all four independent symmetric
third-order components when its source vanishes on an open coordinate germ.
The energy cutoff is refined into that germ before the tangential estimate;
the last component then follows from the localized homogeneous equation by a
second one-sided normal flux inversion. -/
theorem exists_local_four_boundary_derivatives_of_local_source_zero
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (ρ : M → ℝ)
    (O : Set CoordinatePlane) (hO : IsOpen O) (hzO : T z ∈ O)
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
    MemLp ρ 2 ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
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
        ∫ p in Ksource, ρ p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∀ x ∈ O ∩ upperHalfPlane,
      (Ksource.indicator ρ)
        ((extChartAt I c).symm ((T).symm x)) = 0) →
    (∀ x ∈ O ∩ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((ν).restrict (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (h 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (Metric.closedBall (T z) (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 0) N (coordinateAxis 0)
            (Metric.ball (T z) (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ P : CoordinatePlane → ℝ,
            MemLp P 2 (volume.restrict
              (Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (h 0 0) P (coordinateAxis 0)
              (Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane) := by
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
  intro G hρ Hweak hsourcezero hgeq
  obtain ⟨δ₀, D, K, B, W₀, η, ψ, hδ₀, hD, hK, hconv, hKT, hW₀,
      hη, hηc, hηW₀, hηone, hηbounds, hηderiv, hchart, hB, hBT,
      hψ, hψc, hψsB, hlocal, _hunit, hplateauShift, hread⟩ :=
    BoundaryEnergyLocalization.exists_localization e c z hz hzb
  obtain ⟨η', D', hη', hη'c, hη's, hη'one, hη'bounds, hD', hη'deriv⟩ :=
    BoundaryEnergyLocalization.exists_refined_cutoff_in η hη hηc hηbounds
      (T z) hηone O hO hzO
  let Wbase := BoundaryEnergyLocalization.plateauOpen e z W₀ ψ
  let W := Wbase ∩ O
  have hW : IsOpen W :=
    (BoundaryEnergyLocalization.isOpen_plateauOpen e z hW₀).inter hO
  have hηW : tsupport η' ∩ upperHalfPlane ⊆ W := by
    intro x hx
    have hxs := hη's hx.1
    exact ⟨BoundaryEnergyLocalization.support_subset_plateauOpen
      e z hηW₀ hlocal ⟨hxs.1, hx.2⟩, hxs.2⟩
  have hWchart : ∀ y ∈ range I, T y ∈ W →
      y ∈ (extChartAt I c).target := by
    intro y hy hTy
    exact BoundaryEnergyLocalization.plateauOpen_chart e c z hchart y hy hTy.1
  have hWone : ∀ x ∈ W, ψ (q x) = 1 := by
    intro x hx
    exact BoundaryEnergyLocalization.plateauOpen_one e z hx.1
  have hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target :=
    fun _ hx ↦ hBT (hψsB hx)
  have hend : ∀ x ∈ tsupport η' ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → q x ∈ K ∧ q (tangentShift s x) ∈ K := by
    intro x hx s hs
    have hxold : x ∈ tsupport η ∩ upperHalfPlane := ⟨(hη's hx.1).1, hx.2⟩
    have hh := hread (fun _ : M ↦ 0) (fun (_ : Fin 2) (_ : E) ↦ 0)
      x hxold s hs
    exact ⟨hh.1, hh.2.1⟩
  have hplateauShift' : ∀ x ∈ tsupport η' ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        ψ (q x) = 1 ∧ ψ (q (tangentShift s x)) = 1 := by
    intro x hx s hs
    exact hplateauShift x ⟨(hη's hx.1).1, hx.2⟩ s hs
  have hgeqW : ∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x) := by
    intro x hx j
    apply hgeq x ⟨hx.1.2, hx.2⟩
    have hrange := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hzb hx.2
    apply hWchart (q x) hrange
    simpa only [Homeomorph.apply_symm_apply] using hx.1
  obtain ⟨δ, C, hδ, hC, _hδle, henergy⟩ :=
    RiemannianPhysicalHarmonicBoundaryEnergy.uniform_of_local_source_zero
      e c z metric hzb Ksource hKsource ρ base hvalue hK₀ hz₀
      η' hη' hη'c W hW hηW hWchart D' hD'.le
      (fun x ↦ (hη'bounds x).2.2) hη'deriv ψ hψ hψc hψs
      hWone hK hconv hKT δ₀ hδ₀ hend hplateauShift' G hρ Hweak
      (fun x hx ↦ hsourcezero x ⟨hx.1.2, hx.2⟩) hgeqW
  obtain ⟨r, hr, hηplateau, H, hH⟩ :=
    HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives
      η' (hη'.of_le (by norm_num)) hη'c (T z) hη'one (fun i ↦ h 1 i)
      (fun i ↦ base.second_memLp 1 i)
      (fun i ↦ tangentialHessian_integrable base hK₀ hz₀ i)
      δ C hδ hC.le (fun s hs ↦ (henergy s hs).2)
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
  have hSsubW : RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r ⊆ W := by
    intro x hx
    apply hηW
    refine ⟨?_, hx.1⟩
    apply subset_tsupport
    change η' x ≠ 0
    rw [hηplateau x (Metric.ball_subset_closedBall hx.2)]
    exact one_ne_zero
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      q x ∈ (extChartAt I c).target := by
    intro x hx
    have hrange := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hzb hx.1
    apply hWchart (q x) hrange
    simpa only [Homeomorph.apply_symm_apply] using hSsubW hx
  have horig :=
    RiemannianCenteredLocalizedBoundaryEquation.homogeneous_of_local_source_zero
      e c z metric hzb Ksource hKsource ρ base ψ hψ hψc hψs W hWchart
        hWone G hρ Hweak (fun x hx ↦ hsourcezero x ⟨hx.1.2, hx.2⟩) hgeqW
  have horigS : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) = 0 := by
    intro φ hφ hφc hφzero hφS
    exact horig φ (hφ.of_le (by norm_num)) hφc hφzero
      (hφS.trans hSsubW)
  have hclosed := RiemannianCenteredTangentialH3Closure.close
    e c z hzb base ψ hψ hψc hψs r hr
      (fun x hx ↦ hWone x (hSsubW hx)) htarget H
      (fun i ↦ (hH i).1) hthird hmixed horigS
  obtain ⟨N, hNL, hN⟩ := hclosed
  have hp := RiemannianCenteredNormalH3Closure.close
    e c z hzb base ψ hψ hψc hψs r hr
      (fun x hx ↦ hWone x (hSsubW hx)) htarget H
      (fun i ↦ (hH i).1) hthird N hNL hN horigS
  refine ⟨r, hr, H, ?_, hmixed, N, hNL, hN, ?_⟩
  · intro i
    exact ⟨(hH i).1, hthird i⟩
  · simpa only using hp

/-- Global physical harmonicity is the empty-source specialization of the
localized sourced boundary `H³` construction. -/
theorem exists_local_four_boundary_derivatives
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
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((ν).restrict (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (h 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (Metric.closedBall (T z) (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 0) N (coordinateAxis 0)
            (Metric.ball (T z) (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ P : CoordinatePlane → ℝ,
            MemLp P 2 (volume.restrict
              (Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (h 0 0) P (coordinateAxis 0)
              (Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane) := by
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
  apply exists_local_four_boundary_derivatives_of_local_source_zero
    e c z metric hz hzb (∅ : Set M) isCompact_empty (fun _ ↦ 0)
      Set.univ isOpen_univ (mem_univ _) base hvalue hK₀ hz₀ G
  · simp
  · intro v
    exact ⟨(Hweak v).1, by simpa using (Hweak v).2⟩
  · simp
  · intro x hx hxtarget j
    exact hgeq x hx.2 hxtarget j

/-- Backwards-compatible projection retaining only the three components with
a tangential index. -/
theorem exists_local_three_boundary_derivatives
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
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((ν).restrict (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (h 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (Metric.closedBall (T z) (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (h 1 0) N (coordinateAxis 0)
            (Metric.ball (T z) (r / 2) ∩ openUpperHalfPlane) := by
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
  obtain ⟨r, hr, H, hH, hmixed, N, hNL, hN, _P, _hPL, _hP⟩ :=
    exists_local_four_boundary_derivatives e c z metric hz hzb base hvalue
      hK₀ hz₀ G Hweak hgeq
  exact ⟨r, hr, H, hH, hmixed, N, hNL, hN⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryH3

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives_of_local_source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives_of_local_source_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_three_boundary_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryH3.exists_local_three_boundary_derivatives

end AxiomCheck
