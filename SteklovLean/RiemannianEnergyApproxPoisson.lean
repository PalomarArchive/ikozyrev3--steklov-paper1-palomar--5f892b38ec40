module

public import SteklovLean.RiemannianDirichletApproxRepresentative
public import SteklovLean.EnergyL2Pairing

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianEnergyApproxPoisson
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

/-- Intrinsic compact L2 loads admit an energy solution with its actual scalar,
weak differential, exact energy, physical test equation and zero local trace.
With the article convention Δ = div grad, this solves -Δ f = ρ 1_K in the
interior weak sense. The same Dirichlet approximating sequence is retained
with intrinsic, chart derivative and compact scalar convergence.
It does not yet assert weighted W2,2 regularity. -/
theorem exists_solution
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (A : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M):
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
      ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ), MemLp ρ 2 (μ.restrict Kload.val) →
      ∃ (w : DirichletEnergyCompletion.Space I μ) (f : M → ℝ) (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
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
        (∀ v : DirichletEnergySeminorm.Test I μ,
          inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
            ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) ∧
        (∀ z : DirichletEnergyCompletion.Space I μ,
          (∀ v : DirichletEnergySeminorm.Test I μ,
            inner ℝ z (v : DirichletEnergyCompletion.Space I μ) =
              ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) → z = w) ∧
        Measurable f ∧ MemLp (fun x ↦ ‖G x‖) 2 μ ∧
        ‖w‖^2 = (∫ x, ‖G x‖^2 ∂μ) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧ MemLp f 2 (μ.restrict K.val)) ∧
        (∀ v : DirichletEnergySeminorm.Test I μ,
          Integrable (fun x ↦ G x (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x)) μ ∧
          (∫ x, G x (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x) ∂μ) =
            ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) ∧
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
    RiemannianDirichletApproxRepresentative.exists_representative
      e g A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro Kload ρ hρ
  obtain ⟨w, hw, _⟩ := EnergyL2Pairing.exists_unique (V := DirichletEnergyCompletion.Space I μ) (μ.restrict Kload.val) (T Kload) ρ hρ
  obtain ⟨f, G, u, hu, hdiff, hconv, hhaar, hscalar, hf, hG, henergy, hlocal, hpair, hweak, hboundary⟩ := hrep w
  have hload (v : DirichletEnergySeminorm.Test I μ) :
      inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
        ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ := by
    rw [hw v, hT Kload v]
    apply integral_congr_ae
    filter_upwards [EnergyTestLocalL2.reading_ae I μ Kload.val Kload.property v] with x hx
    rw [hx]
  refine ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hload, ?_, hf, hG, henergy, hlocal, ?_, hweak, hboundary⟩
  · intro z hz
    apply (DirichletEnergyCompletion.dense_tests I μ).eq_of_inner_left ℝ
    intro v
    exact (hz v).trans (hload v).symm
  · intro v
    exact ⟨(hpair v).1, (hpair v).2.symm.trans (hload v)⟩

end SteklovLean.RiemannianEnergyApproxPoisson

/-- info: 'SteklovLean.RiemannianEnergyApproxPoisson.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyApproxPoisson.exists_solution
