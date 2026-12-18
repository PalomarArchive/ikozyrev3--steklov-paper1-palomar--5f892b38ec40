module

public import SteklovLean.RiemannianRobinRellichCover
public import SteklovLean.OriginalRobinRellichSource
public import SteklovLean.RobinEnergyLocalReading
public import SteklovLean.OriginalRobinRellichInnerCutoff
public import SteklovLean.RiemannianRobinGreenConormal
public import SteklovLean.HalfSpaceFluxCutoffSource
public import SteklovLean.HalfSpaceGreenCompactCutoff

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinRellichSource
open OriginalRobinRellichSource (Controlled)
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure RiemannianBoundaryLength
open RiemannianChartFlux BoundaryInteriorAtlas
open RiemannianGradient FullChartBoundaryParameter WeakW12LocalTraceClassical
open AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open FullChartFiniteBoundaryCover RiemannianBoundaryFrozenNormalizer
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
open OriginalRobinRellichCover (point)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- Retain the bounded scalar reading family, chosen BEFORE ALL loads,
and the exact AE identity for the SAME canonical scalar throughout this
stage. The original geometric predicates and analytic arguments are reused;
no extra response regularity or compact energy estimate is assumed. -/
theorem exists_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ Tread : RobinEnergyLocalReading.Family I μ ν,
      RobinEnergyLocalReading.OnTests I μ ν Tread ∧
    ∃ (radius : OriginalRobinFixedH2Regularity.Point (M := M) e → ℝ)
      (χ : OriginalRobinFixedH2Regularity.Point (M := M) e → CoordinatePlane → ℝ)
      (O : OriginalRobinFixedH2Regularity.Point (M := M) e → Set CoordinatePlane),
      (∀ p, let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        0 < radius p ∧ ContDiff ℝ ∞ (χ p) ∧ HasCompactSupport (χ p) ∧
        tsupport (χ p) ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        (∀ x, 0 ≤ χ p x ∧ χ p x ≤ 1) ∧
        IsOpen (O p) ∧ T p.coordinate ∈ O p ∧
        O p ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        ∀ x ∈ O p, χ p =ᶠ[𝓝 x] fun _ ↦ 1) ∧
    ∃ (N : ℕ) (P : Fin N → Patch I C) (err : Fin N → ℝ),
      (∀ p ∈ (I).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧ (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l - frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      (∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2) ∧
      (∀ i y, y ∈ (P i).buffer →
        (affine (coordinateFrame e) (-coordinateFrame e (point e C (P i)).coordinate)) y ∈ O (point e C (P i))) ∧
    ∃ (a : Fin N → CoordinatePlane → ℝ) (C₀ : Fin N → ℝ),
      (∀ i, let p := point e C (P i)
        let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i) ⊆ O p ∧
        (∀ x ∈ tsupport (a i), (P i).cutoff (T.symm x) = 1) ∧
        (∀ x, 0 ≤ a i x ∧ a i x ≤ 1) ∧
        (∀ q ∈ (P i).core, a i =ᶠ[𝓝 (T (extChartAt I p.chart q))] fun _ ↦ 1) ∧ 0 ≤ C₀ i) ∧
    ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν), ContMDiff I 𝓘(ℝ, ℝ) 1 ρ →
      let w := RobinBoundaryResponse.solution I μ ν (hρ.toLp ρ)
      let τ := RobinBoundaryResponse.response I μ ν (hρ.toLp ρ)
      ∃ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
        Measurable f ∧ MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        (∀ K : Set M, IsCompact K → MemLp f 2 (μ.restrict K)) ∧
        RobinEnergyLocalReading.Reads I μ ν Tread w f ∧
        WeakFirstChartSemantics.HasWeakDifferential I (b).addHaar b f G ∧
        ‖w‖^2 = (∫ p, ‖G p‖^2 ∂μ) + ∫ p, ((τ : M → ℝ) p)^2 ∂ν ∧
        (∀ v : RobinEnergySeminorm.Test I μ ν,
          Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
          Integrable (fun p ↦ (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
            (∫ p, (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
              ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) ∧
        ∀ i : Fin N,
          let p := point e C (P i)
          let c := p.chart
          let z := p.coordinate
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          let A := fun k l x ↦ χ p x * fluxCoeff I b c k l ((extChartAt I c).symm (T.symm x))
          Controlled
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun j x ↦ gradientFieldChartReading I b c G j (T.symm x))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
            (fun t ↦ density e g z c t *
              (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t)))
            (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t)) A (χ p) (a i) (C₀ i) := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr, hclose, hsmall, hinside, hsolutions⟩ :=
    RiemannianRobinRellichCover.exists_physical_solution e g C hb hcomponent
  let p := fun i : Fin N ↦ point e C (P i)
  let T := fun i : Fin N ↦ affine (coordinateFrame e) (-coordinateFrame e (p i).coordinate)
  let A := fun i k l x ↦ χ (p i) x *
    fluxCoeff I b (p i).chart k l ((extChartAt I (p i).chart).symm ((T i).symm x))
  have hinner (i : Fin N) := OriginalRobinRellichInnerCutoff.exists_cutoff e C (P i) (O (p i))
    (hregions (p i)).2.2.2.2.2.1 (hinside i)
  choose a ha hac has hflat harange haone using hinner
  -- The zero load is used ONLY to extract the already-fixed chart containment.
  -- Its scalar, covector and analytic traces are discarded; every estimate below
  -- is proved separately for the arbitrary physical load quantified later.
  obtain ⟨_f₀, _G₀, _hf₀, _hG₀, _hl₀, _hread₀, _hw₀, _he₀, _hp₀, hgeometry⟩ :=
    hsolutions (fun _ : M ↦ (0 : ℝ)) MemLp.zero' contMDiff_const
  have hchart (i : Fin N) : ∀ x ∈ Metric.ball ((T i) (p i).coordinate) (radius (p i)) ∩ upperHalfPlane,
      (T i).symm x ∈ (extChartAt I (p i).chart).target :=
    fun x hx ↦ (hgeometry (p i)).1 x ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hA (i : Fin N) (k l : Fin 2) : ContDiffOn ℝ 1 (A i k l) upperHalfPlane :=
    RiemannianRobinGreenLocalization.coefficient_regular e (p i).chart (p i).coordinate
      Metric.isOpen_ball (hchart i) (χ (p i)) (hregions (p i)).2.1 (hregions (p i)).2.2.2.1 k l
  choose C₀ hC₀ hbound using fun i : Fin N ↦
    HalfSpaceFluxCutoffSource.exists_uniform_bound (A i) (hA i) (a i) (ha i) (hac i)
  refine ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr, hclose, hsmall, hinside,
    a, C₀, fun i ↦ ⟨ha i, hac i, has i, hflat i, harange i, haone i, hC₀ i⟩, ?_⟩
  intro ρ hρ hρC w τ
  obtain ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, hregularity⟩ := hsolutions ρ hρ hρC
  refine ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, ?_⟩
  intro i pi c z Ti Ai
  obtain ⟨_hchart, H, Q, _hsq, _hsr, hvalue, hconormal⟩ := hregularity (p i)
  let v := fun x ↦ f ((extChartAt I c).symm (Ti.symm x))
  let J := fun j x ↦ gradientFieldChartReading I b c G j (Ti.symm x)
  let v₀ := fun x ↦ χ (p i) x * v x
  let J₀ := fun j ↦ LocalWeakSecondCutoff.first (χ (p i)) v (J j) (coordinateAxis j)
  let H₀ := fun j k ↦ LocalWeakSecondCutoff.second (χ (p i)) v (J j) (J k) (H j k) (coordinateAxis j) (coordinateAxis k)
  have hone (x : CoordinatePlane) (hx : x ∈ O (p i)) := (hregions (p i)).2.2.2.2.2.2.2.2 x hx
  have hvread (x : CoordinatePlane) (hx : x ∈ O (p i)) : v₀ x = v x := by
    dsimp only [v₀]
    rw [(hone x hx).eq_of_nhds, one_mul]
  have hJread (x : CoordinatePlane) (hx : x ∈ O (p i)) (j : Fin 2) : J₀ j x = J j x := by
    have hdχ : fderiv ℝ (χ (p i)) x = 0 := by
      rw [(hone x hx).fderiv_eq]
      simp
    dsimp only [J₀, LocalWeakSecondCutoff.first]
    rw [(hone x hx).eq_of_nhds, hdχ, one_mul, zero_apply, mul_zero, add_zero]
  have hdata := RiemannianRobinGreenConormal.divergence_and_conormal e g C hb c z (p i).in_frontier
    (τ : M → ℝ) ρ G (Lp.memLp τ) hρ hphys Q Metric.isOpen_ball (hregions (p i)).2.2.2.2.2.1
    (hregions (p i)).2.2.2.2.2.2.2.1 (hchart i) (χ (p i)) (hregions (p i)).2.1
    (hregions (p i)).2.2.1 (hregions (p i)).2.2.2.1
    (fun x hx ↦ (hone x hx).eq_of_nhds) (fun x hx ↦ hJread x hx.1)
  have hsource := hbound i v₀ J₀ H₀ Q.value_memLp Q.first_memLp (O (p i)) (has i) hdata.1
  let Q₁ := HalfSpaceGreenCompactCutoff.of_compact Q (a i) (ha i) (hac i)
  have htr := HalfSpaceGreenCompactCutoff.traces Q (a i) (ha i) (hac i) (has i)
    (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
    (fun t ↦ density e g z c t * (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t)))
    (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t)) hvalue
      (hconormal.mono fun t ht hO ↦ (ht hO).1)
  have hvAE : v₀ =ᵐ[(volume.restrict upperHalfPlane).restrict (tsupport (a i))] v :=
    (ae_restrict_mem (isClosed_tsupport (a i)).measurableSet).mono (fun x hx ↦ hvread x (has i hx))
  have hJAE (j : Fin 2) : J₀ j =ᵐ[(volume.restrict upperHalfPlane).restrict (tsupport (a i))] J j :=
    (ae_restrict_mem (isClosed_tsupport (a i)).measurableSet).mono (fun x hx ↦ hJread x (has i hx) j)
  have hvLp := (Q.value_memLp.restrict (tsupport (a i))).ae_eq hvAE
  have hJLp (j : Fin 2) := ((Q.first_memLp j).restrict (tsupport (a i))).ae_eq (hJAE j)
  obtain ⟨hsvalue, hsfirst, hssecond⟩ := HalfSpaceGreenCompactCutoff.support (a i) v₀ J₀ H₀
  refine ⟨H, Q₁, hsvalue, hsfirst, hssecond, htr.1, htr.2, hvLp, hJLp, hsource.1, ?_⟩
  have hvint : (∫ x in tsupport (a i), (v₀ x)^2 ∂(volume.restrict upperHalfPlane)) =
      ∫ x in tsupport (a i), (v x)^2 ∂(volume.restrict upperHalfPlane) :=
    integral_congr_ae (hvAE.mono (fun x hx ↦ congrArg (fun r : ℝ ↦ r^2) hx))
  have hJint (j : Fin 2) : (∫ x in tsupport (a i), (J₀ j x)^2 ∂(volume.restrict upperHalfPlane)) =
      ∫ x in tsupport (a i), (J j x)^2 ∂(volume.restrict upperHalfPlane) :=
    integral_congr_ae ((hJAE j).mono (fun x hx ↦ congrArg (fun r : ℝ ↦ r^2) hx))
  simpa only [hvint, hJint] using hsource.2

end SteklovLean.RiemannianRobinRellichSource

/-- info: 'SteklovLean.RiemannianRobinRellichSource.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichSource.exists_physical_solution
