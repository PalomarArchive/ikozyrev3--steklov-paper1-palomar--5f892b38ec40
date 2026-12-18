module

public import SteklovLean.RiemannianBoundaryMixedDerivatives
public import SteklovLean.RiemannianCenteredBoundaryHessianL2
public import SteklovLean.AffineRestrictedIntegration
public import SteklovLean.RiemannianPhysicalHessianCompactL2
public import SteklovLean.AffineWeakUncentering

@[expose] public section
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryRawSecondDerivatives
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
/-- Raw scalar, first readings and a symmetric second-coordinate derivative matrix
of the same physical solution, all L2 on one closed boundary half-ball. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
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
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall (T z) r, η x = 1) ∧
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
      let J := fun i x ↦ gradientFieldChartReading I b c G i ((T).symm x)
        let V := Metric.closedBall (T z) r
        let O := Metric.ball (T z) r ∩ openUpperHalfPlane
        ∃ Q : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
          V ∩ upperHalfPlane ⊆ T '' (extChartAt I c).target ∧
          (∀ i, MemLp (J i) 2 ((volume.restrict upperHalfPlane).restrict V)) ∧
          (∀ i j, MemLp (Q i j) 2 ((volume.restrict upperHalfPlane).restrict V)) ∧
          (∀ i j, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (J i) (Q i j) (coordinateAxis j) O) ∧
          Q 0 1 = Q 1 0 ∧
          MemLp (fun x ↦ f ((extChartAt I c).symm ((T).symm x))) 2
            ((volume.restrict upperHalfPlane).restrict V) ∧
          (∀ i, WeakDeriv.HasWeakLineDerivAtOn volume
            (fun x ↦ f ((extChartAt I c).symm ((T).symm x))) (J i) (coordinateAxis i) O) ∧
          (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (b).addHaar
            (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
            (fun y ↦ Q i j (T y)) (b i) (b j) ((T).symm '' O)) ∧
          MemLp (fun x ↦ correctedChartHessian
            (basisCovector b (fun k ↦ J k x)) (basisBilinear b (fun k l ↦ Q k l x))
            (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
              ((extChartAt I c).symm ((T).symm x)))) 2
            ((volume.restrict upperHalfPlane).restrict V) ∧
          MemLp (fun y ↦ correctedChartHessian
            (basisCovector b (fun k ↦ gradientFieldChartReading I b c G k y))
            (basisBilinear b (fun k l ↦ Q k l (T y)))
            (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
              ((extChartAt I c).symm y))) 2
            ((b).addHaar.restrict ((T).symm '' (V ∩ upperHalfPlane))) ∧
          let Bmodel := fun y ↦ correctedChartHessian
            (basisCovector b (fun k ↦ gradientFieldChartReading I b c G k y))
            (basisBilinear b (fun k l ↦ Q k l (T y)))
            (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
              ((extChartAt I c).symm y))
          let A := fun p ↦ GenuineWeakW22.chartCovariant2 I c p (Bmodel (extChartAt I c p))
          MemLp (intrinsicHessianHilbertSchmidtNorm («I» := I)
            (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A) 2
            (ν.restrict ((extChartAt I c).symm '' ((T).symm '' (V ∩ upperHalfPlane)))) := by
  intro instMetric instContinuous ν
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit,
    r, hr, hball, hsolution⟩ :=
    RiemannianBoundaryMixedDerivatives.of_physical_solution e c z g hz hzT
  refine ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit,
    r, hr, hball, ?_⟩
  intro K hK ρ hρ G hG hphys u f hf ht htd
  obtain ⟨N, hN, H, hH, hm, _hball, htarget, hJL, hRL, htan, heq, W, hWL, hw⟩ :=
    hsolution K hK ρ hρ G hG hphys u f hf ht htd
  let J := fun i x ↦ χ ((T).symm x)*gradientFieldChartReading I b c G i ((T).symm x) +
    fderiv ℝ χ ((T).symm x) (b i)*f ((extChartAt I c).symm ((T).symm x))
  let Q := fun i j x ↦ if i = (0 : Fin 2) then (if j = (0 : Fin 2) then W x else H 0 x)
    else (if j = (0 : Fin 2) then H 0 x else H 1 x)
  have hs (i : Fin 2) (x : CoordinatePlane)
      (hx : x ∈ Metric.closedBall (T z) r ∩ upperHalfPlane) :
      J i x = gradientFieldChartReading I b c G i ((T).symm x) := by
    have he : x ∈ tsupport η := subset_tsupport η (by
      change η x ≠ 0
      rw [hball x hx.1]
      exact one_ne_zero)
    obtain ⟨hχone, hdχ⟩ := hunit x ⟨he, hx.2⟩
    simp only [J, hχone, hdχ i, one_mul, zero_mul, add_zero]
  have ho : Metric.ball (T z) r ∩ openUpperHalfPlane ⊆
      Metric.closedBall (T z) r ∩ openUpperHalfPlane :=
    fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hsO (i : Fin 2) (x : CoordinatePlane)
      (hx : x ∈ Metric.ball (T z) r ∩ openUpperHalfPlane) :
      J i x = gradientFieldChartReading I b c G i ((T).symm x) :=
    hs i x ⟨(ho hx).1, show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩
  let : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  obtain ⟨hV, hJ, hVc, hfirst, hrest⟩ :=
    OriginalBoundaryEnergyApproximation.on_chart e (b).addHaar c χ hχ hχc z hS hST hsχ hz
      u f (gradientFieldChartReading I b c G) hf ht (fun i ↦ ⟨hG S hS hST i, htd i⟩)
  have hscalar (x : CoordinatePlane) (hx : x ∈ Metric.closedBall (T z) r ∩ upperHalfPlane) :
      scalar e c χ z f x = f ((extChartAt I c).symm ((T).symm x)) := by
    have he : x ∈ tsupport η := subset_tsupport η (by
      change η x ≠ 0
      rw [hball x hx.1]
      exact one_ne_zero)
    have hχone := (hunit x ⟨he, hx.2⟩).1
    simp only [scalar, hχone, one_mul]
  have hraw (i : Fin 2) : MemLp (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x)) 2
      ((volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r)) := by
    apply (hJL i).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet)] with x hx hu
    exact hs i x ⟨hx, hu⟩
  have hQL (i j : Fin 2) : MemLp (Q i j) 2
      ((volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r)) := by
    fin_cases i <;> fin_cases j <;> simp only [Q]
    · exact hWL
    · exact (hH 0).1
    · exact (hH 0).1
    · exact (hH 1).1
  have hdRaw (i j : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x)) (Q i j) (coordinateAxis j)
      (Metric.ball (T z) r ∩ openUpperHalfPlane) := by
    fin_cases i <;> fin_cases j <;> simp only [Q]
    · exact hw.congr_on (hsO 0) (fun _ _ ↦ rfl)
    · exact ((htan 0).restrict ho).congr_on (hsO 0) (fun _ _ ↦ rfl)
    · exact (hm.restrict ho).congr_on (hsO 1) (fun _ _ ↦ rfl)
    · exact ((htan 1).restrict ho).congr_on (hsO 1) (fun _ _ ↦ rfl)
  have hfRaw : MemLp (fun x ↦ f ((extChartAt I c).symm ((T).symm x))) 2
      ((volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r)) := by
    apply (hV.restrict (Metric.closedBall (T z) r)).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet)] with x hx hu
    exact hscalar x ⟨hx, hu⟩
  have hfWeak (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOn volume
      (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
      (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x)) (coordinateAxis i)
      (Metric.ball (T z) r ∩ openUpperHalfPlane) := by
    have hh : WeakDeriv.HasWeakLineDerivAtOn volume (scalar e c χ z f) (J i) (coordinateAxis i)
        (Metric.ball (T z) r ∩ openUpperHalfPlane) :=
      fun φ hφ hc hs ↦ hfirst i φ hφ hc (fun x hx ↦ (hs hx).2)
    exact hh.congr_on (fun x hx ↦ hscalar x ⟨(ho hx).1,
      show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩) (hsO i)
  refine ⟨Q, htarget, hraw, hQL, hdRaw, rfl, hfRaw, hfWeak, ?_, ?_⟩
  · intro i j
    have hflocal : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun x ↦ f ((extChartAt I c).symm ((T).symm x)))
        (fun x ↦ gradientFieldChartReading I b c G i ((T).symm x)) (coordinateAxis i)
        (Metric.ball (T z) r ∩ openUpperHalfPlane) := by
      refine ⟨hfWeak i, ?_⟩
      intro L hL hLO
      have hLV : L ⊆ Metric.closedBall (T z) r := fun x hx ↦ (ho (hLO hx)).1
      have hLU : L ⊆ upperHalfPlane := fun x hx ↦
        show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from (hLO hx).2)
      have hfL := hfRaw.restrict L
      have hjL := (hraw i).restrict L
      rw [Measure.restrict_restrict_of_subset hLV, Measure.restrict_restrict_of_subset hLU] at hfL hjL
      exact ⟨hfL, hjL⟩
    have hh := AffineWeakUncentering.second (b).addHaar volume (coordinateFrame e)
      (-coordinateFrame e z) (hflocal.second (hdRaw i j))
    have hd (k : Fin 2) : (coordinateFrame e).symm (coordinateAxis k) = b k := by
      rw [← coordinateFrame_basis e k, ContinuousLinearEquiv.symm_apply_apply]
    have hmodel : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (b).addHaar
        (fun y ↦ f ((extChartAt I c).symm y)) (gradientFieldChartReading I b c G i)
        (fun y ↦ Q i j (T y)) (b i) (b j)
        ((T).symm '' (Metric.ball (T z) r ∩ openUpperHalfPlane)) := by
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply, hd] using hh
    have hOpen : IsOpen ((T).symm '' (Metric.ball (T z) r ∩ openUpperHalfPlane)) :=
      (T).symm.isOpenMap _ (Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0)))
    have htargetO : (T).symm '' (Metric.ball (T z) r ∩ openUpperHalfPlane) ⊆
        (extChartAt I c).target := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := htarget ⟨(ho hx).1,
        show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩
      simpa only [← he, Homeomorph.symm_apply_apply] using hy
    have hinterior := hOpen.subset_interior_iff.mpr
      (htargetO.trans (extChartAt_target_subset_range c))
    exact hmodel.congr_on (fun y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c f
      ⟨htargetO hy, hinterior hy⟩).symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · let Kc := Metric.closedBall (T z) r ∩ upperHalfPlane
    have hKc : IsCompact Kc := (isCompact_closedBall (T z) r).inter_right isClosed_upper
    have hKT : Kc ⊆ (T).symm ⁻¹' (extChartAt I c).target := by
      intro x hx
      obtain ⟨y, hy, he⟩ := htarget hx
      simpa only [Set.mem_preimage, ← he, Homeomorph.symm_apply_apply] using hy
    have hmeasure : (volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r) =
        volume.restrict Kc := by rw [Measure.restrict_restrict measurableSet_closedBall]
    rw [hmeasure]
    have hcenter := RiemannianCenteredBoundaryHessianL2.tensor e c z volume hKc hKT
      (fun i x ↦ gradientFieldChartReading I b c G i ((T).symm x)) Q
      (fun i ↦ hmeasure ▸ hraw i) (fun i j ↦ hmeasure ▸ hQL i j)
    refine ⟨hcenter, ?_⟩
    let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    have hmodel := (AffineRestrictedIntegration.uncenter_memLp (b).addHaar volume
      (coordinateFrame e) (-coordinateFrame e z) Kc _ 2).mpr hcenter
    simp only [Function.comp_def, Homeomorph.symm_apply_apply] at hmodel
    refine ⟨hmodel, ?_⟩
    have hBcompact : IsCompact ((T).symm '' Kc) := hKc.image (T).symm.continuous
    have hBT : (T).symm '' Kc ⊆ (extChartAt I c).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact hKT hx
    intro Bmodel A
    have hphysical := RiemannianPhysicalHessianCompactL2.physical I (b).addHaar b
      (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) c Bmodel hBcompact hBT hmodel
    exact hphysical

end SteklovLean.RiemannianBoundaryRawSecondDerivatives

/-- info: 'SteklovLean.RiemannianBoundaryRawSecondDerivatives.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryRawSecondDerivatives.of_physical_solution
