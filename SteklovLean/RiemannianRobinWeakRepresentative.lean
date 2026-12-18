module

public import SteklovLean.RobinEnergyWeakTestPairing
public import SteklovLean.ChartWeakLimit
public import SteklovLean.RobinEnergyChartRetainedLimit
public import SteklovLean.RobinEnergyDifferentialNorm
public import SteklovLean.RiemannianRobinRepresentatives
public import SteklovLean.RobinEnergyCompletionDifferential
public import SteklovLean.RobinEnergyScalarConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianRobinWeakRepresentative
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open RiemannianChartArea
open BoundaryInteriorAtlas RiemannianGradient
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every intrinsic Robin energy element has an actual locally L2 scalar and
weak differential, exact gradient-plus-boundary energy and the physical bilinear
identity against all original nonzero-trace tests. One approximating sequence
is retained with scalar, intrinsic differential and full-chart L2 convergence. -/
theorem exists_representative (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e A g hb
    let : IsFiniteMeasure ν := (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e A g hb).1
    ∃ T : ∀ K : {K : Set M // IsCompact K},
        RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K.val),
      (∀ K (u : RobinEnergySeminorm.Test I μ ν), T K (u : RobinEnergyCompletion.Space I μ ν) =
        RobinEnergyTestLocalL2.reading I μ ν K.val K.property u) ∧
      ∀ w : RobinEnergyCompletion.Space I μ ν, ∃ (f : M → ℝ) (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
        (u : ℕ → RobinEnergySeminorm.Test I μ ν),
        Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I μ ν)) atTop (𝓝 w) ∧
        (∀ n, MemLp (fun x ↦ ‖mvfderiv I (RobinEnergySeminorm.fn I μ ν (u n)) x - G x‖) 2 μ) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦
          ‖mvfderiv I (RobinEnergySeminorm.fn I μ ν (u n)) x - G x‖) 2 μ).toReal) atTop (𝓝 0) ∧
        (∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          let q := (extChartAt I c).symm
          let v := frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i
          MemLp (fun y ↦ G (q y) (v (q y))) 2 ((halfSpaceBasis e).addHaar.restrict K) ∧
          Tendsto (fun n ↦ (eLpNorm (fun y ↦
            fderivWithin ℝ (RobinEnergySeminorm.fn I μ ν (u n) ∘ q) (range I) y (halfSpaceBasis e i) -
              G (q y) (v (q y))) 2 ((halfSpaceBasis e).addHaar.restrict K)).toReal) atTop (𝓝 0)) ∧
        (∀ K : {K : Set M // IsCompact K},
          Tendsto (fun n ↦ (eLpNorm (fun x ↦ RobinEnergySeminorm.fn I μ ν (u n) x - f x)
            2 (μ.restrict K.val)).toReal) atTop (𝓝 0)) ∧
        Measurable f ∧ MemLp (fun x ↦ ‖G x‖) 2 μ ∧
        ‖w‖^2 = (∫ x, ‖G x‖^2 ∂μ) +
          ∫ x, ((RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x)^2 ∂ν ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧ MemLp f 2 (μ.restrict K.val)) ∧
        (∀ v : RobinEnergySeminorm.Test I μ ν,
          Integrable (fun x ↦ G x (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) x)) μ ∧
          inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) =
            (∫ x, G x (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) x) ∂μ) +
              ∫ x, (RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x *
                RobinEnergySeminorm.fn I μ ν v x ∂ν) ∧
        WeakFirstChartSemantics.HasWeakDifferential I (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨T, hT, hrep, _⟩ := RiemannianRobinRepresentatives.exists_family e g A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro w
  obtain ⟨u, _, hu, _, _, _⟩ := RobinEnergyCompletionDifferential.exists_approximation I μ ν w
  have hc : CauchySeq u := by
    have h := hu.cauchySeq
    rw [Metric.cauchySeq_iff] at h ⊢
    simpa only [UniformSpace.Completion.dist_eq] using h
  obtain ⟨G, hG, hdiff, hconv, hhaar⟩ := RobinEnergyChartRetainedLimit.exists_limit I (halfSpaceBasis e).addHaar (halfSpaceBasis e) ν u hc
  obtain ⟨f, hf, hlocal⟩ := hrep w
  have hscalar (K : {K : Set M // IsCompact K}) := RobinEnergyScalarConvergence.tendsto I μ ν
    K.property (T K) (hT K) hu f (hlocal K).1
  refine ⟨f, G, u, hu, hdiff, hconv, hhaar, hscalar, hf, hG,
    RobinEnergyDifferentialNorm.energy_eq I μ ν hu G hG hdiff hconv, hlocal,
    (fun v ↦ RobinEnergyWeakTestPairing.inner_eq I μ ν hu G hG hdiff hconv v), ?_⟩
  intro c i
  have HS := CompactChartConvergence.locally I (halfSpaceBasis e).addHaar (halfSpaceBasis e) c
    (fun n S hS ↦ RobinEnergyTestLocalL2.memLp I μ ν hS (u n))
    (fun S hS ↦ (hlocal ⟨S,hS⟩).2)
    (fun S hS ↦ RobinEnergyScalarConvergence.tendsto I μ ν hS (T ⟨S,hS⟩) (hT ⟨S,hS⟩)
      hu f (hlocal ⟨S,hS⟩).1)
  have hmem := LocalL2Congruence.memLp_on (halfSpaceBasis e).addHaar
    (U := ClosableManifold.chartU I c)
    (fun y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c f hy).symm)
    (fun K hK hKU ↦ HS.1 K hK (hKU.trans (ClosableManifold.chartU_subset_target I c)))
  have hs := LocalL2Congruence.tendsto_on (halfSpaceBasis e).addHaar
    (U := ClosableManifold.chartU I c)
    (fun n y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c (RobinEnergySeminorm.fn I μ ν (u n)) hy).symm)
    (fun y hy ↦ (ClosableManifold.chartRep_eq_of_mem I c f hy).symm)
    (fun K hK hKU ↦ HS.2 K hK (hKU.trans (ClosableManifold.chartU_subset_target I c)))
  have H := ChartWeakLimit.on_chart I (halfSpaceBasis e).addHaar (halfSpaceBasis e) c i
    (fun n ↦ RobinEnergySeminorm.regular I μ ν (u n))
    (fun K hK hKU ↦ ⟨hmem K hK hKU,
      (hhaar c i K hK (hKU.trans (ClosableManifold.chartU_subset_target I c))).1⟩) hs
    (fun K hK hKU ↦ (hhaar c i K hK (hKU.trans (ClosableManifold.chartU_subset_target I c))).2)
  apply H.congr_on (fun _ _ ↦ rfl)
  intro y hy
  unfold InvariantFieldChartLimits.gradientFieldChartReading
  rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I (halfSpaceBasis e) c _
    ((extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hy)) i]

end SteklovLean.RiemannianRobinWeakRepresentative

/-- info: 'SteklovLean.RiemannianRobinWeakRepresentative.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinWeakRepresentative.exists_representative
