module

public import SteklovLean.RiemannianEnergyInteriorEstimatePoisson
public import SteklovLean.LocalDifferenceWeakDerivative
public import SteklovLean.OriginalRawFirstL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianEnergySecondWeakPoisson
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
weak differential, exact energy, physical and whole-plane coordinate test equations,
and zero local trace for the SAME covector field.
With the article convention Δ = div grad, this solves -Δ f = ρ 1_K in the
interior weak sense. The same Dirichlet approximating sequence is retained
with intrinsic, chart derivative and compact scalar convergence.
The same intrinsic weak covector additionally has local L2 weak derivatives
in both chart directions, constructed from the uniform difference estimate.
Intrinsic weak Hessian and weighted W2,2 assembly are not asserted here. -/
theorem exists_solution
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
        (∀ (c : M) (K : Set E), IsCompact K → K ⊆ ClosableManifold.chartU I c →
          ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          let q := (BasisPairJacobian.toPair (halfSpaceBasis e)).symm
          let r := (extChartAt I c).symm
          let V := fun n y ↦ ψ (q y) * DirichletEnergySeminorm.fn I μ (u n) (r (q y))
          let W := fun y ↦ ψ (q y) * f (r (q y))
          let J := fun i y ↦ ψ (q y) * G (r (q y))
            (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i (r (q y))) +
            fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f (r (q y))
          ∃ B : Set (ℝ × ℝ), IsCompact B ∧
            B ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) '' ClosableManifold.chartU I c ∧
            (∀ n, ContDiff ℝ 2 (V n) ∧ HasCompactSupport (V n) ∧ tsupport (V n) ⊆ B) ∧
            MemLp W 2 volume ∧ (∀ n, MemLp (V n) 2 volume) ∧
            Tendsto (fun n ↦ (eLpNorm (fun y ↦ V n y - W y) 2 volume).toReal) atTop (𝓝 0) ∧
            ∀ i, MemLp (J i) 2 volume ∧
              (∀ n, MemLp (fun y ↦ fderiv ℝ (V n) y
                (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e i))) 2 volume) ∧
              Tendsto (fun n ↦ (eLpNorm (fun y ↦ fderiv ℝ (V n) y
                (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e i)) - J i y)
                2 volume).toReal) atTop (𝓝 0)) ∧
        (∀ (c : M) (z : E), z ∈ ClosableManifold.chartU I c →
          ∃ r C δ : ℝ, 0 < r ∧ 0 < C ∧ 0 < δ ∧
            Metric.closedBall z (4*r) ⊆ ClosableManifold.chartU I c ∧
            ∀ (k : Fin 2) (h : ℝ), ‖h•BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)‖ < δ →
              let P := fun y ↦ ∑ i : Fin 2,
                (PlaneDifferenceIntegration.quotient
                  (RiemannianInteriorEnergyEstimate.raw_first I (halfSpaceBasis e) c G i)
                  (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)) h y)^2
              IntegrableOn P (BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r) volume ∧
                (∫ y in BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r, P y) ≤ C) ∧
        (∀ (c : M) (z : E), z ∈ ClosableManifold.chartU I c →
          ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.closedBall z (4*r) ⊆ ClosableManifold.chartU I c ∧
            ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i k : Fin 2,
              MemLp (J i k) 2 (volume.restrict (BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r)) ∧
              (∫ y in BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r, (J i k y)^2) ≤ C ∧
              WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
                (RiemannianInteriorEnergyEstimate.raw_first I (halfSpaceBasis e) c G i) (J i k)
                (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k))
                (BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r)) ∧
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
        (∀ (c : M) (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
          tsupport φ ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) '' ClosableManifold.chartU I c →
          let L := BasisPairJacobian.toPair (halfSpaceBasis e)
          let A := fun i y ↦ RiemannianWeakFluxL2.flux I (halfSpaceBasis e) c G i (L.symm y)
          let R := fun y ↦ RiemannianChartArea.area I (halfSpaceBasis e) c
            ((extChartAt I c).symm (L.symm y)) *
            (Kload.val.indicator ρ) ((extChartAt I c).symm (L.symm y))
          let v := fun i ↦ L (halfSpaceBasis e i)
          (∀ i, Integrable (fun y ↦ fderiv ℝ φ y (v i) * A i y) volume) ∧
          Integrable (fun y ↦ φ y * R y) volume ∧
          (∑ i : Fin 2, ∫ y, fderiv ℝ φ y (v i) * A i y) =
            ∫ y, φ y * R y) ∧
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
    RiemannianEnergyInteriorEstimatePoisson.exists_solution e g A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro Kload ρ hρ
  obtain ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, hestimate, hload, hunique,
    hf, hG, he, hlocal, hphys, hcoord, hweak, hboundary⟩ := hrep Kload ρ hρ
  refine ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, hestimate, ?_, hload, hunique,
    hf, hG, he, hlocal, hphys, hcoord, hweak, hboundary⟩
  intro c z hz
  obtain ⟨r, C, δ, hr, hC, hδ, houter, hb⟩ := hestimate c z hz
  let V := BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r
  let K := BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z (4*r)
  have hVc : IsCompact V := (isCompact_closedBall z r).image (BasisPairJacobian.toPair (halfSpaceBasis e)).continuous
  have hKc : IsCompact K := (isCompact_closedBall z (4*r)).image (BasisPairJacobian.toPair (halfSpaceBasis e)).continuous
  have hVK : V ⊆ K := image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hKU : K ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) '' ClosableManifold.chartU I c := image_mono houter
  obtain ⟨δs, hδs, hend⟩ := ImmersionPairFluxBounds.ball_endpoints (halfSpaceBasis e) z r hr
  have hV2 : V ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z (2*r) :=
    image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hshift (k : Fin 2) (h : ℝ) (hh : ‖h•BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)‖ < min δ δs)
      (y : ℝ × ℝ) (hy : y ∈ V) : y+h•BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k) ∈ K := by
    have he := (hend y (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)) h
      (hV2 hy) (lt_of_lt_of_le hh (min_le_right _ _))).2
    exact ⟨_, he, (BasisPairJacobian.toPair (halfSpaceBasis e)).apply_symm_apply _⟩
  have hL (i : Fin 2) := OriginalRawFirstL2.on_compact I (halfSpaceBasis e) c
    (halfSpaceBasis e).addHaar hweak hKc hKU i
  have hex (i k : Fin 2) : ∃ J : ℝ × ℝ → ℝ,
      MemLp J 2 (volume.restrict V) ∧ (∫ y in V, (J y)^2) ≤ C ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (RiemannianInteriorEnergyEstimate.raw_first I (halfSpaceBasis e) c G i) J
        (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)) V := by
    apply LocalDifferenceWeakDerivative.exists_derivative hVc.measurableSet hKc hVK _ (hL i)
      _ (min δ δs) C (lt_min hδ hδs) hC.le
      (fun h _ hh y hy ↦ hshift k h hh y hy)
    intro h _ hh
    obtain ⟨hi, he⟩ := hb k h (lt_of_lt_of_le hh (min_le_left _ _))
    have hdi := PlaneDifferenceWeakSubsequence.local_memLp hVc.measurableSet hKc.measurableSet hVK _ (hL i)
      (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)) h (hshift k h hh)
    apply le_trans (integral_mono_ae hdi.integrable_sq hi ?_) he
    apply Eventually.of_forall
    intro y
    exact Finset.single_le_sum (f := fun j : Fin 2 ↦
      (PlaneDifferenceIntegration.quotient
        (RiemannianInteriorEnergyEstimate.raw_first I (halfSpaceBasis e) c G j)
        (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k)) h y)^2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  choose J hJ using hex
  exact ⟨r, C, hr, hC, houter, J, hJ⟩

end SteklovLean.RiemannianEnergySecondWeakPoisson

/-- info: 'SteklovLean.RiemannianEnergySecondWeakPoisson.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergySecondWeakPoisson.exists_solution
