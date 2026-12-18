module

public import SteklovLean.RiemannianRobinRellichEnergySource
public import SteklovLean.RiemannianRobinRellichEstimate
public import SteklovLean.RiemannianRobinDatumLocalization
public import SteklovLean.RiemannianRobinTangentialEstimate
public import SteklovLean.FullChartRobinCompactMass

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinBoundaryEstimate
open OriginalRobinRellichSource (Controlled)
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure RiemannianBoundaryLength
open RiemannianChartFlux BoundaryInteriorAtlas
open RiemannianGradient FullChartBoundaryParameter WeakW12LocalTraceClassical
open AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open FullChartFiniteBoundaryCover RiemannianBoundaryFrozenNormalizer
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
open OriginalRobinRellichCover (point)
open RiemannianRobinRellichEstimate RiemannianNormalizedRobinConormal
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- Every C¹ physical L² load has the same canonical Robin solution with
both local first traces bounded by its L² norm alone. Metric, cover, both
cutoffs, every constant and the scalar reading family precede all loads.
The physical weak PDE, energy, value trace and full conormal are retained. -/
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
    ∃ (a : Fin N → CoordinatePlane → ℝ) (C₀ B Cboundary : Fin N → ℝ),
      (∀ i, let p := point e C (P i)
        let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i) ⊆ O p ∧
        (∀ x ∈ tsupport (a i), (P i).cutoff (T.symm x) = 1) ∧
        (∀ x, 0 ≤ a i x ∧ a i x ≤ 1) ∧
        (∀ q ∈ (P i).core, a i =ᶠ[𝓝 (T (extChartAt I p.chart q))] fun _ ↦ 1) ∧ 0 ≤ C₀ i ∧ 0 ≤ B i ∧ 0 ≤ Cboundary i) ∧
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
          ((∫ x in tsupport (a i), (f ((extChartAt I c).symm (T.symm x)))^2
              ∂(volume.restrict upperHalfPlane)) +
            (∑ j, ∫ x in tsupport (a i), (gradientFieldChartReading I b c G j (T.symm x))^2
              ∂(volume.restrict upperHalfPlane)) ≤ B i * ‖hρ.toLp ρ‖^2) ∧
          Controlled
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun j x ↦ gradientFieldChartReading I b c G j (T.symm x))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
            (fun t ↦ density e g z c t *
              (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t)))
            (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t)) A (χ p) (a i) (C₀ i) ∧
          BoundaryFirstBound e C (P i)
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun j x ↦ gradientFieldChartReading I b c G j (T.symm x))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
            (fun t ↦ density e g z c t *
              (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t)))
            (χ p) (a i) (Cboundary i * ‖hρ.toLp ρ‖^2) ∧
          ∃ d : ℝ → ℝ,
            MemLp (fun t ↦ a i (boundaryPoint t) * (τ : M → ℝ) (physicalPoint e z c t)) 2 volume ∧
            MemLp d 2 volume ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (fun t ↦ a i (boundaryPoint t) * (τ : M → ℝ) (physicalPoint e z c t)) d 1 univ ∧
            (∫ t, d t ^ 2) ≤ (datumFactor e C (P i))⁻¹ * (Cboundary i * ‖hρ.toLp ρ‖^2) := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr,
    hclose, hsmall, hinside, a, C₀, B, hinner, hsolutions⟩ :=
    RiemannianRobinRellichEnergySource.exists_physical_solution e g C hb hcomponent
  choose K hK hbound using fun i : Fin N ↦
    RiemannianRobinRellichEstimate.exists_uniform_estimate e C (P i)
      (hcut i) (herr i) (hclose i) (hsmall i) (a i)
      (hinner i).1 (hinner i).2.1 (hinner i).2.2.2.1 (hinner i).2.2.2.2.2.2.1
  choose D hD hdatum using fun i : Fin N ↦
    RiemannianRobinDatumLocalization.exists_contractive_bound e C g hb (P i) (a i)
      (hinner i).1 (hinner i).2.2.2.1
  let Cboundary := fun i ↦ 64 * (datumFactor e C (P i) * D i + K i * B i)
  have hCboundary (i : Fin N) : 0 ≤ Cboundary i :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (datumFactor_pos e C (P i)).le (hD i))
      (mul_nonneg (hK i) (hinner i).2.2.2.2.2.2.2))
  refine ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr,
    hclose, hsmall, hinside, a, C₀, B, Cboundary, ?_, ?_⟩
  · intro i pi Ti
    obtain ⟨ha, hac, hs, hflat, hrange, hcore, hC₀, hB⟩ := hinner i
    exact ⟨ha, hac, hs, hflat, hrange, hcore, hC₀, hB, hCboundary i⟩
  · intro ρ hρ hρC w τ
    obtain ⟨f, G, hf, hG, hlocal, hread, hweak, he, hphys, hcontrolled⟩ :=
      hsolutions ρ hρ hρC
    have hτ : ‖τ‖ ≤ ‖hρ.toLp ρ‖ := by
      calc
        _ ≤ ‖RobinBoundaryResponse.response I μ ν‖ * ‖hρ.toLp ρ‖ :=
          (RobinBoundaryResponse.response I μ ν).le_opNorm _
        _ ≤ 1 * ‖hρ.toLp ρ‖ := mul_le_mul_of_nonneg_right
          (RobinBoundaryResponse.norm_response_le I μ ν) (norm_nonneg _)
        _ = _ := one_mul _
    refine ⟨f, G, hf, hG, hlocal, hread, hweak, he, hphys, ?_⟩
    intro i pi c z Ti Ai
    obtain ⟨hmass, hc⟩ := hcontrolled i
    have hχ : ∀ x ∈ tsupport (a i), χ pi =ᶠ[𝓝 x] fun _ ↦ 1 :=
      fun x hx ↦ (hregions pi).2.2.2.2.2.2.2.2 x ((hinner i).2.2.1 hx)
    obtain ⟨_hr, hbfirst⟩ := hbound i (χ pi) hχ
      (fun x ↦ f ((extChartAt I c).symm (Ti.symm x)))
      (fun j x ↦ gradientFieldChartReading I b c G j (Ti.symm x))
      (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
      (fun t ↦ density e g z c t *
        (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t))) hc
    obtain ⟨_hdatumL, hdatumB⟩ := hdatum i ρ hρ τ hτ
    have hsize : 64 * (datumFactor e C (P i) *
        (∫ t, correctedDatum e C (P i) (a i)
          (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
          (fun t ↦ density e g z c t *
            (ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t))) t ^ 2) +
        K i * ((∫ x in tsupport (a i), (f ((extChartAt I c).symm (Ti.symm x)))^2
          ∂(volume.restrict upperHalfPlane)) +
          ∑ j, ∫ x in tsupport (a i), (gradientFieldChartReading I b c G j (Ti.symm x))^2
            ∂(volume.restrict upperHalfPlane))) ≤ Cboundary i * ‖hρ.toLp ρ‖^2 := by
      have hd := mul_le_mul_of_nonneg_left hdatumB (datumFactor_pos e C (P i)).le
      have hm := mul_le_mul_of_nonneg_left hmass (hK i)
      calc
        _ ≤ 64 * (datumFactor e C (P i) * (D i * ‖hρ.toLp ρ‖^2) +
            K i * (B i * ‖hρ.toLp ρ‖^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hd hm) (by norm_num)
        _ = _ := by dsimp only [Cboundary]; ring
    have hfinal := hbfirst.mono e C (P i) _ _ _ _ _ _ hsize
    exact ⟨hmass, hc, hfinal,
      RiemannianRobinTangentialEstimate.exists_weakLine e C (P i) _ _ _ _ _ _ hfinal⟩

end SteklovLean.RiemannianRobinBoundaryEstimate

/-- info: 'SteklovLean.RiemannianRobinBoundaryEstimate.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinBoundaryEstimate.exists_physical_solution
