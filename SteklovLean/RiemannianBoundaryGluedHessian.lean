module

public import SteklovLean.RiemannianBoundaryRawSecondDerivatives
public import SteklovLean.RiemannianHessianBoundaryAgreement
public import SteklovLean.BoundaryHalfBallShrink
public import SteklovLean.RiemannianPhysicalHessianCoefficientL2
public import SteklovLean.OriginalCenteredFixedHessian

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryGluedHessian
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits ImmersionFluxDerivatives
open WeakCotangentTransition WeakCorrectedHessianTransition CovariantHessianTransition
open InducedLeviChristoffelTransition InducedCorrectedHessianBundle WeakCorrectedHessianGluing
open WeakW12LocalTraceClassical
open HalfSpaceDirichletDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

set_option maxHeartbeats 800000 in
/-- The same glued intrinsic representative has physical L2 norm on a derived
boundary half-ball, from the intrinsic weak equation and first approximation. -/
theorem of_physical_solution
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I)) (hzT : z ∈ (extChartAt I c).target) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    ∃ (δ₀ D κ B C : ℝ) (S : Set E) (U : Set CoordinatePlane)
      (η : CoordinatePlane → ℝ) (χ : E → ℝ),
      0 < δ₀ ∧ 0 < D ∧ 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      IsCompact S ∧ S ⊆ (extChartAt I c).target ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ∩ range I ⊆ S ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, χ ((T).symm x) = 1 ∧
        ∀ i : Fin 2, fderiv ℝ χ ((T).symm x) (b i) = 0) ∧
    ∃ s : ℝ, 0 < s ∧
    ∀ (K : Set M) (_hK : IsCompact K) (ρ : M → ℝ)
      (_hρ : MemLp ρ 2 (ν.restrict K)),
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ (C : Set E), IsCompact C → C ⊆ (extChartAt I c).target →
        ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 ((b).addHaar.restrict C)) →
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (u : ℕ → Test I ν) (f : M → ℝ),
      MemLp f 2 (ν.restrict ((extChartAt I c).symm '' S)) →
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ fn I ν (u n) p - f p)
        2 (ν.restrict ((extChartAt I c).symm '' S))).toReal) atTop (𝓝 0) →
      (∀ i, Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderivWithin ℝ (fn I ν (u n) ∘ (extChartAt I c).symm) (range I) y (b i) -
          gradientFieldChartReading I b c G i y) 2 ((b).addHaar.restrict S)).toReal)
          atTop (𝓝 0)) →
      ∀ A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
        RiemannianInteriorHessian.Represents I b (b).addHaar f G A →
        OriginalCenteredFixedHessian.OnBall
            (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
            (fun i x ↦ gradientFieldChartReading I b c G i ((T).symm x))
            (T z) s ∧
          MemLp (intrinsicHessianHilbertSchmidtNorm («I» := I)
            (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A) 2
            (ν.restrict ((extChartAt I c).symm '' ((T).symm ''
              (Metric.closedBall (T z) s ∩ upperHalfPlane)))) ∧
          let Km := (T).symm '' (Metric.closedBall (T z) s ∩ upperHalfPlane)
          IsCompact Km ∧ Km ⊆ (extChartAt I c).target ∧
          ∃ (O : Set E) (J : Fin 2 → Fin 2 → E → ℝ), IsOpen O ∧
            Km ∩ interior (range I) ⊆ O ∧
            (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (b).addHaar
              (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
              (J i j) (b i) (b j) O) ∧
            ∀ i j, MemLp (fun p ↦ A p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) 2
              (ν.restrict ((extChartAt I c).symm '' Km)) := by
  intro instMetric instContinuous ν
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit,
    r, hr, _hball, hsolution⟩ :=
    RiemannianBoundaryRawSecondDerivatives.of_physical_solution e c z g hz hzT
  refine ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit,
    r / 2, by positivity, ?_⟩
  intro K hK ρ hρ G hG hphys u f hf ht htd A hA
  obtain ⟨Q, htarget, hraw, hQL, hdRaw, hsym, hfRaw, hfWeak, hweak,
    hcenter, hmodel, hphysical⟩ := hsolution K hK ρ hρ G hG hphys u f hf ht htd
  let Kraw := Metric.closedBall (T z) r ∩ upperHalfPlane
  let Uraw := Metric.ball (T z) r ∩ openUpperHalfPlane
  have hmeasureRaw :
      (volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r) =
        volume.restrict Kraw := by
    rw [Measure.restrict_restrict measurableSet_closedBall]
  have hfBall : MemLp
      (fun x ↦ f ((extChartAt I c).symm ((T).symm x))) 2
      (volume.restrict Kraw) := by
    rw [← hmeasureRaw]
    exact hfRaw
  have hJBall (i : Fin 2) : MemLp
      (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x)) 2
      (volume.restrict Kraw) := by
    rw [← hmeasureRaw]
    exact hraw i
  have hQBall (i j : Fin 2) : MemLp (Q i j) 2
      (volume.restrict Kraw) := by
    rw [← hmeasureRaw]
    exact hQL i j
  have hUK : Uraw ⊆ Kraw := by
    intro x hx
    exact ⟨Metric.ball_subset_closedBall hx.1,
      show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩
  have hfirstLocal (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
        (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x))
        (coordinateAxis i) Uraw := by
    refine ⟨hfWeak i, ?_⟩
    intro L hL hLU
    have hLK : L ⊆ Kraw := hLU.trans hUK
    have hfL := hfBall.restrict L
    have hJL := (hJBall i).restrict L
    rw [Measure.restrict_restrict_of_subset hLK] at hfL hJL
    exact ⟨hfL, hJL⟩
  have hOnBall : OriginalCenteredFixedHessian.OnBall
      (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
      (fun i x ↦ gradientFieldChartReading I b c G i ((T).symm x))
      (T z) r := by
    exact ⟨Q, hfBall, fun i ↦ ⟨hJBall i, hfirstLocal i,
      fun j ↦ ⟨hQBall i j, hdRaw i j⟩⟩⟩
  let Kc := Metric.closedBall (T z) (r/2) ∩ upperHalfPlane
  let Km := (T).symm '' Kc
  let Om := (T).symm '' (Metric.ball (T z) r ∩ openUpperHalfPlane)
  let Bmodel := fun y ↦ correctedChartHessian
    (basisCovector b (fun k ↦ gradientFieldChartReading I b c G k y))
    (basisBilinear b (fun k l ↦ Q k l (T y)))
    (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
      ((extChartAt I c).symm y))
  let Aloc := fun p ↦ GenuineWeakW22.chartCovariant2 I c p (Bmodel (extChartAt I c p))
  have hsmall : Kc ⊆ Metric.closedBall (T z) r ∩ upperHalfPlane := by
    intro x hx
    exact ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  have hKc : IsCompact Kc := (isCompact_closedBall (T z) (r/2)).inter_right isClosed_upper
  have hKm : IsCompact Km := hKc.image (T).symm.continuous
  have hKT : Km ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := htarget (hsmall hx)
    simpa only [← he, Homeomorph.symm_apply_apply] using hy
  have hOm : IsOpen Om := (T).symm.isOpenMap _
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0)))
  have hKS : Km ∩ interior (range I) ⊆ Om := BoundaryHalfBallShrink.interior_subset e z hz hr
  have hP : IsCompact ((extChartAt I c).symm '' Km) :=
    hKm.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hL : MemLp (intrinsicHessianHilbertSchmidtNorm («I» := I)
      (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) Aloc) 2
      (ν.restrict ((extChartAt I c).symm '' Km)) :=
    hphysical.mono_measure (Measure.restrict_mono (image_mono (image_mono hsmall)) le_rfl)
  have hlocal : MemLp (intrinsicHessianHilbertSchmidtNorm («I» := I)
      (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e)))
      (RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart («I» := I)
        b c (gradientFieldChartReading I b c G) (fun i j y ↦ Q i j (T y)))) 2
      (ν.restrict ((extChartAt I c).symm '' Km)) := by
    apply hL.ae_eq
    filter_upwards [ae_restrict_mem hP.measurableSet] with p hp
    obtain ⟨y, hy, rfl⟩ := hp
    have hpSource := (extChartAt I c).map_target (hKT hy)
    have hsame : Aloc ((extChartAt I c).symm y) =
        RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart («I» := I)
          b c (gradientFieldChartReading I b c G)
          (fun i j y ↦ Q i j (T y)) ((extChartAt I c).symm y) := by
      dsimp only [Aloc, Bmodel,
        RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart]
      rw [(extChartAt I c).left_inv hpSource]
    unfold intrinsicHessianHilbertSchmidtNorm
    dsimp only
    rw [hsame]
  have hOnSmall : OriginalCenteredFixedHessian.OnBall
      (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
      (fun i x ↦ gradientFieldChartReading I b c G i ((T).symm x))
      (T z) (r / 2) := by
    obtain ⟨H, hfH, hJH⟩ := hOnBall
    let Ksmall := Metric.closedBall (T z) (r / 2) ∩ upperHalfPlane
    let Usmall := Metric.ball (T z) (r / 2) ∩ openUpperHalfPlane
    have hKsmall : Ksmall ⊆ Kraw := fun x hx ↦
      ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
    have hUsmall : Usmall ⊆ Uraw := fun x hx ↦
      ⟨Metric.ball_subset_ball (by linarith) hx.1, hx.2⟩
    refine ⟨H, ?_, fun i ↦ ⟨?_, (hJH i).2.1.restrict hUsmall,
      fun j ↦ ⟨?_, ((hJH i).2.2 j).2.restrict hUsmall⟩⟩⟩
    · exact hfH.mono_measure (Measure.restrict_mono hKsmall le_rfl)
    · exact (hJH i).1.mono_measure (Measure.restrict_mono hKsmall le_rfl)
    · exact ((hJH i).2.2 j).1.mono_measure
        (Measure.restrict_mono hKsmall le_rfl)
  refine ⟨hOnSmall, ?_, hKm, hKT, Om, (fun i j y ↦ Q i j (T y)),
    hOm, hKS, hweak, ?_⟩
  · exact RiemannianHessianBoundaryAgreement.norm_L2 I b (b).addHaar
      (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) f G A hA c
      (fun i j y ↦ Q i j (T y)) hOm hweak hKm hKT hKS hlocal
  · intro i j
    let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    have hBS : MemLp Bmodel 2 ((b).addHaar.restrict Km) :=
      hmodel.mono_measure (Measure.restrict_mono (image_mono hsmall) le_rfl)
    have hc := RiemannianPhysicalHessianCoefficientL2.physical I (b).addHaar b c
      Bmodel hKm hKT hBS (b i) (b j)
    have he := RiemannianHessianBoundaryAgreement.ae_eq I b (b).addHaar f G A hA c
      (fun i j y ↦ Q i j (T y)) hOm hweak hKm hKT hKS
    apply hc.ae_eq
    filter_upwards [he, ae_restrict_mem hP.measurableSet] with p hp hpK
    obtain ⟨y, hy, rfl⟩ := hpK
    rw [hp]
    dsimp only [Bmodel,
      RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart]
    rw [(extChartAt I c).left_inv ((extChartAt I c).map_target (hKT hy))]

end SteklovLean.RiemannianBoundaryGluedHessian

/-- info: 'SteklovLean.RiemannianBoundaryGluedHessian.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryGluedHessian.of_physical_solution
