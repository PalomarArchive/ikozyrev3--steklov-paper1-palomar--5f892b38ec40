module

public import SteklovLean.OriginalRobinEnergyWeakRepresentative
public import SteklovLean.ClassicalBoundaryWeakLimit
public import SteklovLean.FullChartCutoffBoundaryLocalization

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalRobinEnergyBoundaryRepresentative
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open BoundaryInteriorAtlas RiemannianGradient FullChartBoundaryParameter
open WeakW12LocalTraceClassical AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The completion boundary class is exactly the genuine localized first weak
trace of the SAME locally L2 scalar and weak differential. Its identification is
proved by one retained classical sequence and the actual boundary chart measure. -/
theorem exists_representative (F : C2Immersion (M := M) I)
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := FullChartGlobalBoundaryMeasure.boundaryMeasure e A F hb
    let : IsFiniteMeasure ν := (FullChartGlobalBoundaryMeasure.boundaryMeasure_spec e A F hb).1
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
            (HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc : ℝ → ℝ) =ᵐ[volume]
              fun t ↦ ψ (linePoint e z t) *
                (RobinEnergyCompletion.boundary I μ ν w : M → ℝ) (physicalPoint e z c t) := by
  intro g instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨T, hT, hrep⟩ := OriginalRobinEnergyWeakRepresentative.exists_representative e F A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro w
  obtain ⟨f,G,u,hu,hdiff,hconv,hhaar,hscalar,hf,hG,he,hlocal,hpair,hweak⟩ := hrep w
  refine ⟨f,G,u,hu,hdiff,hconv,hhaar,hscalar,hf,hG,he,hlocal,hpair,hweak,?_⟩
  intro c ψ hψ hψc z K hK hKT hs hz q r V J
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  obtain ⟨hV,hJ,hVc,H,htrace⟩ := ClassicalBoundaryWeakLimit.on_chart e
    (halfSpaceBasis e).addHaar c ψ hψ hψc z hK hKT hs hz
    (fun n ↦ RobinEnergySeminorm.fn I μ ν (u n))
    (fun n ↦ RobinEnergySeminorm.regular I μ ν (u n)) f
    (fun i y ↦ G ((extChartAt I c).symm y)
      (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i
        ((extChartAt I c).symm y)))
    (hlocal ⟨_,hS⟩).2 (hscalar ⟨_,hS⟩) (fun i ↦ hhaar c i K hK hKT)
  refine ⟨hV,hJ,hVc,H,?_⟩
  obtain ⟨L,hL⟩ := FullChartCutoffBoundaryLocalization.exists_localization e A F hb
    c z hz hK hKT ψ hψ.continuous hs
  have hN (n : ℕ) : ContDiffOn ℝ 1
      (scalar e c ψ z (RobinEnergySeminorm.fn I μ ν (u n))) upperHalfPlane :=
    scalar_contDiffOn e c hKT ψ hψ z hs hz
      ((RobinEnergySeminorm.regular I μ ν (u n)).of_le (by norm_num))
  have hNc (n : ℕ) := scalar_hasCompactSupport e c ψ z hψc (RobinEnergySeminorm.fn I μ ν (u n))
  have hn (n : ℕ) : L (RobinEnergyCompletion.boundary I μ ν (u n)) =
      HalfSpaceWeakFirstTrace.trace (withinApprox (hN n) (hNc n)) := by
    apply Lp.ext
    filter_upwards [hL (RobinEnergyCompletion.boundary I μ ν (u n))
      (RobinEnergySeminorm.fn I μ ν (u n)) (RobinEnergyCompletion.boundary_coe_ae I μ ν (u n)),
      trace_withinApprox (hN n) (hNc n)] with t ht htr
    rw [ht,htr]
    dsimp only [scalar]
    rw [← linePoint_eq_inverse_affine]
    rfl
  have hlim := (L.continuous.tendsto (RobinEnergyCompletion.boundary I μ ν w)).comp
    (((RobinEnergyCompletion.boundary I μ ν).continuous.tendsto w).comp hu)
  have hEq : HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc =
      L (RobinEnergyCompletion.boundary I μ ν w) :=
    tendsto_nhds_unique htrace (hlim.congr hn)
  rw [hEq]
  exact hL (RobinEnergyCompletion.boundary I μ ν w) _ Filter.EventuallyEq.rfl

end SteklovLean.OriginalRobinEnergyBoundaryRepresentative

/-- info: 'SteklovLean.OriginalRobinEnergyBoundaryRepresentative.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinEnergyBoundaryRepresentative.exists_representative
