module

public import SteklovLean.RiemannianRobinRellichSource
public import SteklovLean.FullChartRobinCompactMass

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinRellichEnergySource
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


/-- Bound every compact zeroth/first mass in the actual cutoff source by
one L2 load norm. The reading family, finite cover, both cutoffs, source
constants and mass constants are all chosen BEFORE the load. The unchanged
`Controlled` witness is retained, so its divergence bound is immediately
at most `C₀ i * B i * ‖ρ‖²`, with the same fields and conormal traces. -/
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
    ∃ (a : Fin N → CoordinatePlane → ℝ) (C₀ B : Fin N → ℝ),
      (∀ i, let p := point e C (P i)
        let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i) ⊆ O p ∧
        (∀ x ∈ tsupport (a i), (P i).cutoff (T.symm x) = 1) ∧
        (∀ x, 0 ≤ a i x ∧ a i x ≤ 1) ∧
        (∀ q ∈ (P i).core, a i =ᶠ[𝓝 (T (extChartAt I p.chart q))] fun _ ↦ 1) ∧ 0 ≤ C₀ i ∧ 0 ≤ B i) ∧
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
            (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t)) A (χ p) (a i) (C₀ i) := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr,
    hclose, hsmall, hinside, a, C₀, hinner, hsolutions⟩ :=
    RiemannianRobinRellichSource.exists_physical_solution e g C hb hcomponent
  choose B hB hmass using fun i : Fin N ↦
    FullChartRobinCompactMass.exists_bound e C ν Tread (P i) (a i)
      (hinner i).2.1 (hinner i).2.2.2.1
  refine ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr,
    hclose, hsmall, hinside, a, C₀, B, ?_, ?_⟩
  · intro i pi Ti
    obtain ⟨ha, hac, hs, hflat, hrange, hcore, hC₀⟩ := hinner i
    exact ⟨ha, hac, hs, hflat, hrange, hcore, hC₀, hB i⟩
  · intro ρ hρ hρC w τ
    obtain ⟨f, G, hf, hG, hlocal, hread, hweak, he, hphys, hcontrolled⟩ :=
      hsolutions ρ hρ hρC
    have hw : ‖w‖ ≤ ‖hρ.toLp ρ‖ := by
      calc
        _ ≤ ‖RobinBoundaryResponse.solution I μ ν‖ * ‖hρ.toLp ρ‖ :=
          (RobinBoundaryResponse.solution I μ ν).le_opNorm _
        _ ≤ 1 * ‖hρ.toLp ρ‖ := mul_le_mul_of_nonneg_right
          (RobinBoundaryResponse.norm_solution_le I μ ν) (norm_nonneg _)
        _ = _ := one_mul _
    have henergy : (∫ p, ‖G p‖^2 ∂μ) ≤ ‖hρ.toLp ρ‖^2 := by
      have htrace : 0 ≤ ∫ p, ((τ : M → ℝ) p)^2 ∂ν := integral_nonneg fun p ↦ sq_nonneg _
      have hnorm := pow_le_pow_left₀ (norm_nonneg _) hw 2
      linarith only [he, htrace, hnorm]
    refine ⟨f, G, hf, hG, hlocal, hread, hweak, he, hphys, ?_⟩
    intro i pi c z Ti Ai
    have hJ : ∀ j, MemLp (fun x ↦ gradientFieldChartReading I b c G j (Ti.symm x))
        2 ((volume.restrict upperHalfPlane).restrict (tsupport (a i))) := by
      obtain ⟨_H, _Q, _hsv, _hsJ, _hsH, _hvalue, _hconormal, _hvL, hJL, _hrest⟩ := hcontrolled i
      exact hJL
    exact ⟨hmass i (hρ.toLp ρ) f G hread hG henergy hJ, hcontrolled i⟩

end SteklovLean.RiemannianRobinRellichEnergySource

/-- info: 'SteklovLean.RiemannianRobinRellichEnergySource.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichEnergySource.exists_physical_solution
