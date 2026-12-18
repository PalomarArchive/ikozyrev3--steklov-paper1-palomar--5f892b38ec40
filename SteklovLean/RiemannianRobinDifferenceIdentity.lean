module

public import SteklovLean.RobinEnergyLocalReading
public import SteklovLean.RiemannianRobinBoundaryRepresentative
public import SteklovLean.RobinBoundaryResponse
public import SteklovLean.RiemannianRobinLocalizedDifferenceEquation
public import SteklovLean.RobinWeakDifferenceEquation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinDifferenceIdentity
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive HalfSpaceWithinGreen
open RiemannianBoundaryLength RiemannianGlobalBoundaryMeasure
open RiemannianChartFlux
open BoundaryInteriorAtlas RiemannianGradient FullChartBoundaryParameter
open WeakW12LocalTraceClassical AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstCalculus
open HalfSpaceDirichletDifference HalfSpaceTangentialTranslation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Every physical L2 load has a canonical Robin solution satisfying the
shifted difference identity in every valid boundary localization. The SAME
physical scalar, covector and response trace determine all slots. Geometry
chooses one buffer before all small steps; the common approximation, flux L2,
weighted boundary L2 and weak limit passage are all derived internally.
This identity does not yet give a uniform second derivative estimate. -/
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
    ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν),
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
        (∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          MemLp (gradientFieldChartReading I b c G i) 2 ((b).addHaar.restrict K)) ∧
        ∀ (c : M) (z : E), z ∈ frontier (range I) →
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          ∀ η : CoordinatePlane → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
            ∀ U : Set CoordinatePlane, IsOpen U → tsupport η ∩ upperHalfPlane ⊆ U →
            (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) →
            ∃ δ : ℝ, 0 < δ ∧ ∃ (K : Set E) (ψ : E → ℝ),
              IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧
              HasCompactSupport ψ ∧ tsupport ψ ∩ range I ⊆ K ∧
              (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
                let y := T.symm (tangentShift s x)
                y ∈ K ∧ (ψ =ᶠ[𝓝 y] fun _ ↦ 1) ∧ ψ y = 1 ∧ fderiv ℝ ψ y = 0) ∧
              let A := fun i ↦ (K.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)) ∘ T.symm
              let u := fun t ↦ ψ (linePoint e z t) * (τ : M → ℝ) (physicalPoint e z c t)
              let m := fun t ↦ density e g z c t * u t
              let r := fun t ↦ density e g z c t * (ψ (linePoint e z t) * ρ (physicalPoint e z c t))
              let V := scalar e c ψ z f
              let J := fun i x ↦ ψ (T.symm x) * G ((extChartAt I c).symm (T.symm x))
                (frame (trivializationAt E (TangentSpace I (M := M)) c) b i
                  ((extChartAt I c).symm (T.symm x))) +
                fderiv ℝ ψ (T.symm x) (b i) * f ((extChartAt I c).symm (T.symm x))
              (∀ i, MemLp (A i) 2 volume) ∧ MemLp u 2 volume ∧ MemLp m 2 volume ∧ MemLp r 2 volume ∧
              RobinWeakDifferenceEquation.LocalIdentity A m r η V J u δ := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨Tread, hTread, hrep⟩ :=
    RiemannianRobinBoundaryRepresentative.exists_representative e g C hb hcomponent
  refine ⟨Tread, hTread, ?_⟩
  intro ρ hρ w τ
  obtain ⟨f, G, seq, _hseq, _hdiff, _hconv, hhaar, _hscalar, hf, hG, he, hlocal, hpair, hweak, htrace⟩ :=
    hrep w
  have hcomponents (c : M) (i : Fin 2) (K : Set E) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I c).target) :
      MemLp (gradientFieldChartReading I b c G i) 2 ((b).addHaar.restrict K) := by
    apply ((hhaar c i K hK hKT).1).ae_eq
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    dsimp only [gradientFieldChartReading]
    rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c _
      (by simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)) i]
  have hphys (v : RobinEnergySeminorm.Test I μ ν) :
      Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
      Integrable (fun p ↦ (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
      Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
      (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
        (∫ p, (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
          ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν := by
    refine ⟨(hpair v).1,
      (Lp.memLp τ).integrable_mul (RobinEnergySeminorm.memLp_trace I μ ν v),
      hρ.integrable_mul (RobinEnergySeminorm.memLp_trace I μ ν v), ?_⟩
    calc
      _ = inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) := (hpair v).2.symm
      _ = ∫ p, ρ p * (RobinEnergyCompletion.boundary I μ ν v : M → ℝ) p ∂ν :=
        RobinBoundaryResponse.load_eq I μ ν ρ hρ v
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [RobinEnergyCompletion.boundary_coe_ae I μ ν v] with p hp
        rw [hp]
  refine ⟨f, G, hf, hG, (fun K hK ↦ (hlocal ⟨K, hK⟩).2), (fun K ↦ (hlocal K).1), hweak, he, hphys, hcomponents, ?_⟩
  intro c z hz T η hη hηc U hU hs hchart
  obtain ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, hA, hu, hm, hr, heq⟩ :=
    RiemannianRobinLocalizedDifferenceEquation.of_physical_solution e C g hb c z hz (τ : M → ℝ) ρ
      (Lp.memLp τ) hρ G (fun K hK hKT i ↦ hcomponents c i K hK hKT) hphys
      η hη hηc U hU hs hchart
  refine ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, ?_⟩
  intro A u m r V J
  refine ⟨hA, hu, hm, hr, ?_⟩
  obtain ⟨hV, hJ, hVc, H, htr⟩ := htrace c ψ hψ hψc z K hK hKT hsψ hz
  unfold RobinWeakDifferenceEquation.LocalIdentity
  refine ⟨HalfSpaceWeakFirstApprox.approx hV hJ H hVc, htr, ?_⟩
  intro a ha L q
  exact RobinWeakDifferenceEquation.of_weak_first _ _ _
    (fun i ↦ (hA i).restrict upperHalfPlane) hm hr η hη hηc hV hJ H hVc hu htr a
    (fun v hv _ ↦ (heq v hv a ha).2.2.2)

end SteklovLean.RiemannianRobinDifferenceIdentity

/-- info: 'SteklovLean.RiemannianRobinDifferenceIdentity.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDifferenceIdentity.exists_physical_solution
