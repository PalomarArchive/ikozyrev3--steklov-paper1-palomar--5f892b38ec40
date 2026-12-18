module

public import SteklovLean.HalfSpaceMixedWeakBridge
public import SteklovLean.RiemannianCenteredLocalizedPhysicalEquation
public import SteklovLean.RiemannianCenteredFluxRegularity
public import SteklovLean.RiemannianBoundaryUniformEnergy
public import SteklovLean.RiemannianCoordinateLoadL2
public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.HalfSpaceCompactReadingL1
public import SteklovLean.HalfSpaceLocalEnergyBound
public import SteklovLean.HalfSpaceTotalSourceEnergy
public import SteklovLean.OriginalPhysicalEnergyComparison
public import SteklovLean.OriginalSelectedEnergyComparison
public import SteklovLean.OriginalBoundaryShiftedEnergyIdentity
public import SteklovLean.HalfSpaceDifferenceFluxEquation
public import SteklovLean.BoundaryShiftedDifferenceEquation
public import SteklovLean.OriginalBoundaryEnergyApproximation
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryMixedDerivatives
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits ImmersionFluxDerivatives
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

/-- All second coordinate derivatives of the SAME original localized first readings:
both tangent derivatives, the opposite mixed derivative, and the pure normal
derivative, with L2 up to the boundary and a common physical equation. -/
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
      ∃ N : ℝ, 0 < N ∧
        let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
          fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
        let V := Metric.closedBall (T z) r
        ∃ H : Fin 2 → CoordinatePlane → ℝ,
          (∀ i : Fin 2, MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict V) ∧
            (∫ x in V, (H i x)^2 ∂volume.restrict upperHalfPlane) ≤ N ∧
            ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
              IntegrableOn (fun x ↦ H i x*φ x) V (volume.restrict upperHalfPlane) ∧
              IntegrableOn (fun x ↦ J i x*fderiv ℝ φ x (coordinateAxis 1)) V
                (volume.restrict upperHalfPlane) ∧
              (∫ x in V, H i x*φ x ∂volume.restrict upperHalfPlane) =
                -(∫ x in V, J i x*fderiv ℝ φ x (coordinateAxis 1) ∂volume.restrict upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (J 1) (H 0) (coordinateAxis 0)
            (V ∩ openUpperHalfPlane) ∧
          (∀ x ∈ V, η x = 1) ∧
          (V ∩ upperHalfPlane ⊆ T '' (extChartAt I c).target) ∧
          (∀ i, MemLp (J i) 2 ((volume.restrict upperHalfPlane).restrict V)) ∧
          MemLp (fun x ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
            (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) 2
            ((volume.restrict upperHalfPlane).restrict V) ∧
          (∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (J i) (H i) (coordinateAxis 1)
            (V ∩ openUpperHalfPlane)) ∧
          (∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ V ∩ openUpperHalfPlane →
            (∫ x, ∑ i : Fin 2, (∑ j : Fin 2,
              RiemannianChartFlux.fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm x))*J j x) *
              fderiv ℝ φ x (coordinateAxis i)) =
            ∫ x, (RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
              (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) * φ x) ∧
          ∃ W : CoordinatePlane → ℝ,
            MemLp W 2 ((volume.restrict upperHalfPlane).restrict V) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (J 0) W (coordinateAxis 0)
              (Metric.ball (T z) r ∩ openUpperHalfPlane) := by
  intro instMetric instContinuous ν
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit, huniform⟩ :=
    RiemannianBoundaryUniformEnergy.of_physical_solution e c z g hz hzT
  obtain ⟨r, hr, hball, hfixed⟩ :=
    HalfSpaceLocalEnergyBound.exists_neighborhood_before_data η
      (hη.of_le (by norm_num)) hηc (T z) hone
  refine ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit,
    r, hr, hball, ?_⟩
  intro K hK ρ hρ G hG hphys u f hf ht htd
  obtain ⟨δ, N, hδ, hN, hδle, hV, hJ, hb⟩ :=
    huniform K hK ρ hρ G hG hphys u f hf ht htd
  let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
    fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
  have hlocal := hfixed J hJ δ N (fun a ha ↦ (hb a ha).2)
  have hi (i : Fin 2) : Integrable (J i) (volume.restrict upperHalfPlane) :=
    (HalfSpaceCompactReadingL1.reading T χ hχc (gradientFieldChartReading I b c G i) (b i)
      (fun x ↦ f ((extChartAt I c).symm ((T).symm x))) (hJ i)).2
  have hex (i : Fin 2) := HalfSpaceWeakDifferenceIdentification.exists_derivative
    (Metric.closedBall (T z) r) (J i) (hJ i) (hi i) δ N hδ hN.le
    (fun a ha ↦ (hlocal a ha i).2)
  choose H hH using hex
  let : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  obtain ⟨hV', hJ', hVc, hweak, hzero, htests, hvalue, hfirst⟩ :=
    OriginalBoundaryEnergyApproximation.on_chart e (b).addHaar c χ hχ hχc z hS hST hsχ hz
      u f (gradientFieldChartReading I b c G) hf ht (fun i ↦ ⟨hG S hS hST i, htd i⟩)
  have hm := (HalfSpaceMixedWeakBridge.recover J hV hJ hweak (hH 0).1
    (fun φ hφ hc hs ↦ ((hH 0).2.2 φ hφ hc hs).2.2)).2
  have hunitV (x : CoordinatePlane) (hx : x ∈ Metric.closedBall (T z) r ∩ upperHalfPlane) :
      χ ((T).symm x) = 1 ∧ ∀ i : Fin 2, fderiv ℝ χ ((T).symm x) (b i) = 0 := by
    apply hunit x
    refine ⟨subset_tsupport η ?_, hx.2⟩
    change η x ≠ 0
    rw [hball x hx.1]
    exact one_ne_zero
  have htarget : Metric.closedBall (T z) r ∩ upperHalfPlane ⊆ T '' (extChartAt I c).target := by
    intro x hx
    refine ⟨(T).symm x, hST (hsχ ⟨?_, ?_⟩), (T).apply_symm_apply x⟩
    · apply subset_tsupport χ
      change χ ((T).symm x) ≠ 0
      rw [(hunitV x hx).1]
      exact one_ne_zero
    · exact FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2
  have hsource := RiemannianCoordinateLoadL2.on_compact I (b).addHaar b
    hK hρ c hS hST
  let sourceLp := hsource.toLp _
  have hsourceRead := CompactAffineL2Convergence.reading_ae (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) hS χ hχ.continuous sourceLp
    hsource.coeFn_toLp
  have hload : MemLp ((S.indicator (fun y ↦ χ y *
      (RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
        (K.indicator ρ) ((extChartAt I c).symm y)))) ∘ (T).symm) 2 volume :=
    (Lp.memLp (CompactAffineL2Convergence.reading (b).addHaar volume
      (coordinateFrame e) (-coordinateFrame e z) hS χ hχ.continuous sourceLp)).ae_eq
      hsourceRead
  have hloadLocal : MemLp (fun x ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
      (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) 2
      ((volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r)) := by
    apply ((hload.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r)).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet)] with x hx hu
    have hχone := (hunitV x ⟨hx, hu⟩).1
    have hsx : (T).symm x ∈ S := by
      apply hsχ
      refine ⟨subset_tsupport χ ?_, FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hu⟩
      change χ ((T).symm x) ≠ 0
      rw [hχone]
      exact one_ne_zero
    simp only [Function.comp_apply, indicator_of_mem hsx, hχone, one_mul]
  have htan (i : Fin 2) := HalfSpaceMixedWeakBridge.interior (coordinateAxis 1)
    ((hJ i).restrict (Metric.closedBall (T z) r)) (hH i).1
    (fun φ hφ hc hs ↦ ((hH i).2.2 φ hφ hc hs).2.2)
  have heq (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Metric.closedBall (T z) r ∩ openUpperHalfPlane) :
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2,
        RiemannianChartFlux.fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm x))*J j x) *
        fderiv ℝ φ x (coordinateAxis i)) =
      ∫ x, (RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
        (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) * φ x := by
    have hsU : tsupport φ ⊆ Metric.closedBall (T z) r ∩ upperHalfPlane :=
      fun x hx ↦ ⟨(hs hx).1, show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from (hs hx).2)⟩
    exact RiemannianCenteredLocalizedPhysicalEquation.localized e c z g K hK ρ hz hρ G hphys χ f
      (Metric.closedBall (T z) r ∩ upperHalfPlane) hunitV φ hφ hc hsU
      (fun x hx ↦ ⟨htarget (hsU hx), (hs hx).2⟩)
  refine ⟨N, hN, H, hH, hm, hball, htarget,
    (fun i ↦ (hJ i).restrict _), hloadLocal, htan, heq, ?_⟩
  let Kc := Metric.closedBall (T z) r ∩ upperHalfPlane
  let Uc := Metric.ball (T z) r ∩ openUpperHalfPlane
  have hKc : IsCompact Kc := (isCompact_closedBall (T z) r).inter_right HalfSpaceWithinGreen.isClosed_upper
  have hKS : Kc ⊆ (T).symm ⁻¹' (extChartAt I c).target := by
    intro x hx
    obtain ⟨y, hy, he⟩ := htarget hx
    simpa only [Set.mem_preimage, ← he, Homeomorph.symm_apply_apply] using hy
  have hUc : IsOpen Uc := Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hUK : Uc ⊆ Kc := fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1,
    show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩
  have hUS : Uc ⊆ interior ((T).symm ⁻¹' (extChartAt I c).target) :=
    hUc.subset_interior_iff.mpr (hUK.trans hKS)
  have hsub : Uc ⊆ Metric.closedBall (T z) r ∩ openUpperHalfPlane :=
    fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hmeasure : (volume.restrict upperHalfPlane).restrict (Metric.closedBall (T z) r) =
      volume.restrict Kc := by
    rw [Measure.restrict_restrict measurableSet_closedBall]
  have hn := RiemannianCenteredFluxRegularity.close e c z hKc hKS hUc hUK hUS J H
    (fun x ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
      (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) (H 0)
    (fun i ↦ hmeasure ▸ (hJ i).restrict (Metric.closedBall (T z) r))
    (fun i ↦ hmeasure ▸ (hH i).1) (hmeasure ▸ hloadLocal) (hmeasure ▸ (hH 0).1)
    (fun i ↦ (htan i).restrict hsub) (hm.restrict hsub)
    (fun φ hφ hc hs ↦ heq φ hφ hc (hs.trans hsub))
  exact ⟨_, hmeasure.symm ▸ hn.1, hn.2⟩

end SteklovLean.RiemannianBoundaryMixedDerivatives

/-- info: 'SteklovLean.RiemannianBoundaryMixedDerivatives.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryMixedDerivatives.of_physical_solution
