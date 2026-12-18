module

public import SteklovLean.EnergyWeakTestPairing
public import SteklovLean.EnergyBoundaryZeroTrace
public import SteklovLean.ChartWeakLimit
public import SteklovLean.EnergyChartRetainedLimit
public import SteklovLean.EnergyDifferentialNorm
public import SteklovLean.RiemannianDirichletWeakRepresentative
public import SteklovLean.EnergyCompletionDifferential
public import SteklovLean.EnergyScalarConvergence
public import SteklovLean.CompactL2Gluing
public import SteklovLean.CompatibleEnergyReadings
public import SteklovLean.EnergyLocalL2Restriction
public import SteklovLean.OriginalEnergyLocalL2
public import SteklovLean.CompactEnergyControl
public import SteklovLean.DirichletEnergyDefinite
public import SteklovLean.DirichletEnergyTests
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.BoundaryGlobalEnergyControl
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianDirichletApproxRepresentative
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open WeakW12LocalTraceClassical AffineHaarWeakTransport RiemannianGradient
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every intrinsic Dirichlet energy completion element has a measurable locally L2
scalar representative with exact energy, an actual global weak differential,
zero localized weak trace in every physical boundary chart, and the physical
bilinear energy identity against every original test. The same Dirichlet test
sequence is retained with intrinsic, chart-derivative and compact scalar convergence. -/
theorem exists_representative
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ T : ∀ K : {K : Set M // IsCompact K},
        DirichletEnergyCompletion.Space I μ →L[ℝ] Lp ℝ 2 (μ.restrict K.val),
      (∀ K (u : DirichletEnergySeminorm.Test I μ), T K (u : DirichletEnergyCompletion.Space I μ) =
        EnergyTestLocalL2.reading I μ K.val K.property u) ∧
      ∀ w : DirichletEnergyCompletion.Space I μ, ∃ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
        (u : ℕ → DirichletEnergySeminorm.Test I μ),
        Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I μ)) atTop (𝓝 w) ∧
        (∀ n, MemLp (fun x ↦ ‖mvfderiv I (DirichletEnergySeminorm.fn I μ (u n)) x - G x‖) 2 μ) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦
          ‖mvfderiv I (DirichletEnergySeminorm.fn I μ (u n)) x - G x‖) 2 μ).toReal) atTop (𝓝 0) ∧
        (∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          let q := (extChartAt I c).symm
          let v := frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i
          MemLp (fun y ↦ G (q y) (v (q y))) 2 ((halfSpaceBasis e).addHaar.restrict K) ∧
          Tendsto (fun n ↦ (eLpNorm (fun y ↦
            fderivWithin ℝ (DirichletEnergySeminorm.fn I μ (u n) ∘ q) (range I) y (halfSpaceBasis e i) -
              G (q y) (v (q y))) 2 ((halfSpaceBasis e).addHaar.restrict K)).toReal) atTop (𝓝 0)) ∧
        (∀ K : {K : Set M // IsCompact K},
          Tendsto (fun n ↦ (eLpNorm (fun x ↦ DirichletEnergySeminorm.fn I μ (u n) x - f x)
            2 (μ.restrict K.val)).toReal) atTop (𝓝 0)) ∧
        Measurable f ∧ MemLp (fun x ↦ ‖G x‖) 2 μ ∧
        ‖w‖^2 = (∫ x, ‖G x‖^2 ∂μ) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧ MemLp f 2 (μ.restrict K.val)) ∧
        (∀ v : DirichletEnergySeminorm.Test I μ,
          Integrable (fun x ↦ G x (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x)) μ ∧
          inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
            ∫ x, G x (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x) ∂μ) ∧
        WeakFirstChartSemantics.HasWeakDifferential I (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
        ∀ (c : M) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ (z : E) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          tsupport ψ ∩ range I ⊆ K → z ∈ frontier (range I) →
          let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
          let r := (extChartAt I c).symm
          let V := scalar e c ψ z f
          let J := fun i y ↦ ψ (q y) * G (r (q y))
            (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i (r (q y))) +
            fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f (r (q y))
          ∃ (hV : MemLp V 2 (volume.restrict upperHalfPlane))
            (hJ : ∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane))
            (hVc : HasCompactSupport (upperHalfPlane.indicator V))
            (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume V (J i) (coordinateAxis i) openUpperHalfPlane),
            HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc = 0 := by
  intro instMetric instContinuous μ instFinite
  obtain ⟨T, hT, hrep⟩ :=
    RiemannianDirichletWeakRepresentative.exists_representative e g A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro w
  obtain ⟨u, _, hu, _, _, _⟩ := EnergyCompletionDifferential.exists_approximation I μ w
  have hc : CauchySeq u := by
    have h := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at h ⊢
    simpa only [UniformSpace.Completion.dist_eq] using h
  obtain ⟨f, _G₀, hf, _hG₀, _hnorm₀, hlocal, _hpair₀, _hweak₀⟩ := hrep w
  obtain ⟨G, hG, hdiff, hconv, hhaar, hboundary⟩ := EnergyBoundaryZeroTrace.exists_limit e (halfSpaceBasis e).addHaar u hc f
    (fun S hS ↦ (hlocal ⟨S, hS⟩).2)
    (fun S hS ↦ EnergyScalarConvergence.tendsto I μ hS (T ⟨S, hS⟩) (hT ⟨S, hS⟩)
      hu f (hlocal ⟨S, hS⟩).1)
  have hscalar (K : {K : Set M // IsCompact K}) := EnergyScalarConvergence.tendsto I μ
    K.property (T K) (hT K) hu f (hlocal K).1
  refine ⟨f, G, u, hu, hdiff, hconv, hhaar, hscalar, hf, hG, EnergyDifferentialNorm.energy_eq I μ hu G hG hdiff hconv, hlocal,
    (fun v ↦ EnergyWeakTestPairing.inner_eq I μ hu G hG hdiff hconv v), ?_, hboundary⟩
  intro c i
  have HS := CompactChartConvergence.locally I (halfSpaceBasis e).addHaar (halfSpaceBasis e) c
    (fun n S hS ↦ EnergyTestLocalL2.memLp I μ hS (u n))
    (fun S hS ↦ (hlocal ⟨S,hS⟩).2)
    (fun S hS ↦ EnergyScalarConvergence.tendsto I μ hS (T ⟨S,hS⟩) (hT ⟨S,hS⟩)
      hu f (hlocal ⟨S,hS⟩).1)
  have hmem := LocalL2Congruence.memLp_on (halfSpaceBasis e).addHaar
    (U := ClosableManifold.chartU I c)
    (fun y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c f hy).symm)
    (fun K hK hKU ↦ HS.1 K hK (hKU.trans (ClosableManifold.chartU_subset_target I c)))
  have hs := LocalL2Congruence.tendsto_on (halfSpaceBasis e).addHaar
    (U := ClosableManifold.chartU I c)
    (fun n y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c (DirichletEnergySeminorm.fn I μ (u n)) hy).symm)
    (fun y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c f hy).symm)
    (fun K hK hKU ↦ HS.2 K hK (hKU.trans (ClosableManifold.chartU_subset_target I c)))
  have H := ChartWeakLimit.on_chart I (halfSpaceBasis e).addHaar (halfSpaceBasis e) c i
    (fun n ↦ DirichletEnergySeminorm.regular I μ (u n))
    (fun K hK hKU ↦ ⟨hmem K hK hKU,
      (hhaar c i K hK (hKU.trans (ClosableManifold.chartU_subset_target I c))).1⟩) hs
    (fun K hK hKU ↦ (hhaar c i K hK (hKU.trans (ClosableManifold.chartU_subset_target I c))).2)
  apply H.congr_on (fun _ _ ↦ rfl)
  intro y hy
  unfold InvariantFieldChartLimits.gradientFieldChartReading
  rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I (halfSpaceBasis e) c _
    ((extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hy)) i]

end SteklovLean.RiemannianDirichletApproxRepresentative

/-- info: 'SteklovLean.RiemannianDirichletApproxRepresentative.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirichletApproxRepresentative.exists_representative
