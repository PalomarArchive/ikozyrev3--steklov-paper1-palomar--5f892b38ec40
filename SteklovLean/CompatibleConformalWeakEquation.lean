module

public import SteklovLean.CompatibleConformalWeakL2
public import SteklovLean.LocalConformalFlux

@[expose] public section

/-! # The original completed weak functions satisfy the flat weak equation

The constructed conformal chart turns the actual metric vector density into
the already proved weak derivative pair. The right side remains the original
completed Laplacian with its genuine area/Jacobian density.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix
namespace SteklovLean.CompatibleConformalWeakEquation
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport
open LocalWeakChainRule CompatibleInteriorCanonicalReadings WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- Original minimal geometry gives a single local chart on which every element
of the original full completion has its true local L2 weak derivative graph and
the flat weak Poisson identity, with the original completed Laplacian source. -/
theorem exists_local_weak_equation (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ w, e w = (chartRep I c (F.immersionCoordinate a) w, v w)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ w ∈ e.source,
        (e w).1 = F.immersionCoordinate a ((extChartAt I c).symm w) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w ∧
        (∀ j : Fin 2, fderiv ℝ e w (b j) =
          (derivativeMatrix F b c a v w 0 j, derivativeMatrix F b c a v w 1 j)) ∧
        0 < (derivativeMatrix F b c a v w).det ∧
        (derivativeMatrix F b c a v w).det⁻¹ •
          (derivativeMatrix F b c a v w * fluxMatrix F b c ((extChartAt I c).symm w) *
            (derivativeMatrix F b c a v w).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          let V : E → E := fun w ↦ ∑ i, flux I μ b F rho δ hE C c u i w • b i
          let f : E → ℝ := fun w ↦ area F b c ((extChartAt I c).symm w) *
            ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
              CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x)
                : M → ℝ) ((extChartAt I c).symm w)
          let s := chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn
          let d := first I μ b F rho δ hE C c u
          (∀ w : ℝ × ℝ, HasWeakLineDerivAtOnLocallyL2 volume
            (s ∘ e.symm) (inverseFirst b e d w) w e.target) ∧
          (∀ y ∈ e.target, transportFlux (BasisPairJacobian.toPair b) e V y =
            (inverseFirst b e d (1, 0) y, inverseFirst b e d (0, 1) y)) ∧
          ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
            Integrable (fun y ↦ inverseFirst b e d (1, 0) y * fderiv ℝ φ y (1, 0) +
              inverseFirst b e d (0, 1) y * fderiv ℝ φ y (0, 1)) ∧
            Integrable (fun y ↦ transportSource (BasisPairJacobian.toPair b) e f y * φ y) ∧
            (∫ y, inverseFirst b e d (1, 0) y * fderiv ℝ φ y (1, 0) +
              inverseFirst b e d (0, 1) y * fderiv ℝ φ y (0, 1)) =
              -(∫ y, transportSource (BasisPairJacobian.toPair b) e f y * φ y) := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    CompatibleConformalWeakL2.exists_local_divergence_and_weakL2
      I μ b F rho δ hE C c hrho hpos hminimal hz
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x
  obtain ⟨u, hu, hdiv, hweak⟩ := H x
  refine ⟨u, hu, hweak, ?_⟩
  dsimp only at hdiv ⊢
  let V : E → E := fun w ↦ ∑ i, flux I μ b F rho δ hE C c u i w • b i
  let d := first I μ b F rho δ hE C c u
  have hf (y : ℝ × ℝ) (hy : y ∈ e.target) :
      transportFlux (BasisPairJacobian.toPair b) e V y =
        (inverseFirst b e d (1, 0) y, inverseFirst b e d (0, 1) y) := by
    have hx := e.map_target hy
    have hj := MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e
      (e.symm y) (hp (e.symm y) hx).2.2.1
    apply LocalConformalFlux.transportFlux_eq_inverseFirst b e
      (hce.differentiableOn (by norm_num)) (hci.differentiableOn (by norm_num)) V d hy
      (derivativeMatrix F b c a v (e.symm y))
      (fluxMatrix F b c ((extChartAt I c).symm (e.symm y)))
      (hp (e.symm y) hx).2.2.1
    · rw [hj]
      exact (hp (e.symm y) hx).2.2.2.1
    · rw [hj]
      exact (hp (e.symm y) hx).2.2.2.2
    · rfl
  refine ⟨hf, ?_⟩
  intro φ hφ hφc hφU
  have hs := hdiv φ hφ hφc hφU
  have hlin (l : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
      l (a, b) = a * l (1, 0) + b * l (0, 1) := by
    have hpair : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hpair, map_add, map_smul, map_smul]
    rfl
  have heq (y : ℝ × ℝ) :
      fderiv ℝ φ y (transportFlux (BasisPairJacobian.toPair b) e V y) =
        inverseFirst b e d (1, 0) y * fderiv ℝ φ y (1, 0) +
        inverseFirst b e d (0, 1) y * fderiv ℝ φ y (0, 1) := by
    by_cases hy : y ∈ e.target
    · rw [hf y hy, hlin]
    · rw [fderiv_of_notMem_tsupport ℝ (fun ht ↦ hy (hφU ht))]
      simp
  refine ⟨hs.1.congr (Eventually.of_forall heq), hs.2.1, ?_⟩
  exact (integral_congr_ae (Eventually.of_forall heq)).symm.trans hs.2.2

/-- The kernel of the actual completed Laplacian satisfies the flat weak
harmonic equation. Zero is transported as an a.e. assertion through the original
weighted physical measure and the genuine nonlinear chart measure law. -/
theorem exists_local_weak_harmonic (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ w, e w = (chartRep I c (F.immersionCoordinate a) w, v w)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ w ∈ e.source,
        (e w).1 = F.immersionCoordinate a ((extChartAt I c).symm w) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w ∧
        (∀ j : Fin 2, fderiv ℝ e w (b j) =
          (derivativeMatrix F b c a v w 0 j, derivativeMatrix F b c a v w 1 j)) ∧
        0 < (derivativeMatrix F b c a v w).det ∧
        (derivativeMatrix F b c a v w).det⁻¹ •
          (derivativeMatrix F b c a v w * fluxMatrix F b c ((extChartAt I c).symm w) *
            (derivativeMatrix F b c a v w).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          let s := chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn
          let d := first I μ b F rho δ hE C c u
          (∀ w : ℝ × ℝ, HasWeakLineDerivAtOnLocallyL2 volume
            (s ∘ e.symm) (inverseFirst b e d w) w e.target) ∧
          ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
            Integrable (fun y ↦ inverseFirst b e d (1, 0) y * fderiv ℝ φ y (1, 0) +
              inverseFirst b e d (0, 1) y * fderiv ℝ φ y (0, 1)) ∧
            (∫ y, inverseFirst b e d (1, 0) y * fderiv ℝ φ y (1, 0) +
              inverseFirst b e d (0, 1) y * fderiv ℝ φ y (0, 1)) = 0 := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    exists_local_weak_equation I μ b F rho δ hE C c hrho hpos hminimal hz
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, hweak, _, hpoisson⟩ := H x
  refine ⟨u, hu, hweak, ?_⟩
  dsimp only at hpoisson ⊢
  let ell : M → ℝ := (show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
    CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x)
  have hz0 : ell =ᵐ[MS.mu0 I μ b rho (δ + 2)] 0 := by
    dsimp only [ell]
    rw [hxzero]
    exact Lp.coeFn_zero ℝ 2 _
  have hzchart := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I μ b c
    hrho.measurable hpos (2 * (δ + 2)) hz0
  have hzsource : ∀ᵐ w ∂μ.restrict e.source, ell ((extChartAt I c).symm w) = 0 := by
    filter_upwards [ae_restrict_of_ae hzchart, ae_restrict_mem e.open_source.measurableSet] with w hw hwU
    exact hw (hsub hwU).1
  have hj (w : E) (hw : w ∈ e.source) :
      LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e w ≠ 0 := by
    rw [MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e w (hp w hw).2.2.1]
    exact (hp w hw).2.2.2.1.ne'
  have hztarget := (LocalHaarJacobian.ae_source_iff μ volume (BasisPairJacobian.toPair b) e
    (hce.differentiableOn (by norm_num)) hj
    (fun w ↦ ell ((extChartAt I c).symm w) = 0)).mp hzsource
  have hzall := (ae_restrict_iff' e.open_target.measurableSet).mp hztarget
  intro φ hφ hφc hφU
  have hs := hpoisson φ hφ hφc hφU
  refine ⟨hs.1, hs.2.2.trans ?_⟩
  have heq : (fun y ↦ transportSource (BasisPairJacobian.toPair b) e
      (fun w ↦ area F b c ((extChartAt I c).symm w) * ell ((extChartAt I c).symm w)) y * φ y)
      =ᵐ[volume] 0 := by
    filter_upwards [hzall] with y hy
    by_cases hyU : y ∈ e.target
    · simp only [transportSource, hy hyU, mul_zero, zero_mul, Pi.zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hyU (hφU ht)), mul_zero]
      rfl
  rw [integral_congr_ae heq]
  simp

end SteklovLean.CompatibleConformalWeakEquation

/-- info: 'SteklovLean.CompatibleConformalWeakEquation.exists_local_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleConformalWeakEquation.exists_local_weak_equation

/-- info: 'SteklovLean.CompatibleConformalWeakEquation.exists_local_weak_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleConformalWeakEquation.exists_local_weak_harmonic
