module

public import SteklovLean.RiemannianRobinCutoffReading
public import SteklovLean.RiemannianBoundaryDensityDifference
public import SteklovLean.RobinBulkBoundaryEstimate
public import SteklovLean.BoundaryEnergyLocalization

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinBulkBoundaryEstimate
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive HalfSpaceWithinGreen
open RiemannianBoundaryLength RiemannianGlobalBoundaryMeasure
open RiemannianChartFlux
open BoundaryInteriorAtlas RiemannianGradient FullChartBoundaryParameter FullChartBoundaryBuffer
open WeakW12LocalTraceClassical AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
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

/-- At every genuine boundary chart point, the canonical Robin solution
has a simultaneous bulk and boundary difference estimate. The intrinsic
metric supplies ellipticity, the actual boundary length supplies positive
mass, and the retained first approximation controls the scalar remainder.
All cutoffs and constants precede every small signed step. The same physical
scalar, covector and response trace determine every slot. The load-difference
term is retained; no H1 response or H2 solution is assumed or concluded. -/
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
        ∀ (c : M) (z : E), z ∈ (extChartAt I c).target → z ∈ frontier (range I) →
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          ∃ (δ κ β L N : ℝ) (η : CoordinatePlane → ℝ) (K : Set E) (ψ : E → ℝ),
            0 < δ ∧ 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 ≤ N ∧
            ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
            (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
            IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧
            HasCompactSupport ψ ∧ tsupport ψ ∩ range I ⊆ K ∧
            (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
              let y := T.symm (tangentShift a x)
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
            RobinWeakDifferenceEquation.LocalIdentity A m r η V J u δ ∧
            ∀ a : ℝ, ‖boundaryPoint a‖ < δ → RobinBulkBoundaryEstimate.Bound η J u r κ β L N a := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨Tread, hTread, hsolutions⟩ :=
    RiemannianRobinDifferenceIdentity.exists_physical_solution e g C hb hcomponent
  refine ⟨Tread, hTread, ?_⟩
  intro ρ hρ w τ
  obtain ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, _hcomponents, hidentity⟩ :=
    hsolutions ρ hρ
  refine ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, ?_⟩
  intro c z hz hzb T
  obtain ⟨s, D, R, U, η, hs, hD, hR, hconv, hRT, hU, hη, hηc, hηU, hone, hnorm, hd,
    hchart, hend⟩ := BoundaryEnergyCutoffRegion.exists_region e c z hz hzb
  obtain ⟨κ, B, C₀, hκ, hB, hC, hbulk⟩ :=
    RiemannianLocalizedEnergyComparison.integrated e c z hR hconv hRT
  obtain ⟨β, L, hβ, hL, hden, hdiff⟩ :=
    RiemannianBoundaryDensityDifference.density_bounds e z c g hzb hR hconv hRT
  obtain ⟨δ₀, hδ₀, K, ψ, hK, hKT, hψ, hψc, hsψ, hplateau, hA, hu, hm, hr, hid⟩ :=
    hidentity c z hzb η (hη.of_le (by simp)) hηc U hU (fun _ hx ↦ hηU hx.1) hchart
  obtain ⟨δ, hδ, hsmall⟩ := BoundaryEnergyLocalization.small_step (b 1) hs hδ₀
  refine ⟨δ, κ, β, L, B + C₀*D, η, K, ψ, hδ, hκ, hβ, hL, by positivity,
    hη, hηc, hone, hnorm, hK, hKT, hψ, hψc, hsψ,
    fun x hx a ha ↦ hplateau x hx a (hsmall a ha).1, ?_⟩
  intro A u m r V J
  obtain ⟨S, htrace, heq⟩ := hid
  refine ⟨hA, hu, hm, hr, ⟨S, htrace, fun a ha ↦ heq a (hsmall (-a) ha).1⟩, ?_⟩
  intro a ha
  have hstep := hsmall a ha
  have hread := RiemannianRobinCutoffReading.shifted e c z f G K hKT ψ η δ₀ hδ₀ hplateau
  have hcomparison := hbulk G (fun x ↦ f ((extChartAt I c).symm (T.symm x))) V J A η
    (hη.of_le (by simp)) hηc S.first_memLp (fun i ↦ (hA i).restrict upperHalfPlane)
    S.value_memLp a D hD.le (by
      intro x hx
      have hends := hend x hx a hstep.2.2
      exact ⟨hends.1, hends.2, (hnorm x).2.2, hd x, hread x hx a hstep.1⟩)
  have hline (t : ℝ) (ht : η (boundaryPoint t) ≠ 0) :
      t ∈ boundaryParameters e z R ∧ t + a ∈ boundaryParameters e z R := by
    have hx : boundaryPoint t ∈ tsupport η ∩ upperHalfPlane :=
      ⟨subset_tsupport η ht, by simp [upperHalfPlane, boundaryPoint]⟩
    have hends := hend (boundaryPoint t) hx a hstep.2.2
    simpa only [boundaryParameters_eq_inverse_affine, mem_ofPred_eq, tangentShift_boundary] using hends
  exact RobinBulkBoundaryEstimate.from_balance A m u (density e g z c) r η
    (hη.of_le (by simp)) hηc S hm hu hr κ β L B C₀ D a hκ hβ hL.le hC hD.le
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun t ht ↦ hden (t+a) (hline t ht).2)
    (fun t ht ↦ hdiff t (hline t ht).1 a (hline t ht).2)
    hcomparison (heq a hstep.2.1).2.2.2

end SteklovLean.RiemannianRobinBulkBoundaryEstimate

/-- info: 'SteklovLean.RiemannianRobinBulkBoundaryEstimate.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinBulkBoundaryEstimate.exists_physical_solution
