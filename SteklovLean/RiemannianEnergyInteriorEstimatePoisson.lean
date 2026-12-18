module

public import SteklovLean.RiemannianEnergyInteriorPoisson
public import SteklovLean.RiemannianInteriorEnergyEstimate
public import SteklovLean.RiemannianPairLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianEnergyInteriorEstimatePoisson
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
interior weak sense. The SAME original approximating sequence is retained
with intrinsic, chart derivative and compact scalar convergence.
The intrinsic weak covector additionally has a uniform local unweighted
gradient-difference estimate. It does not yet assert weak second derivatives
or weighted W2,2 regularity. -/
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
    RiemannianEnergyInteriorPoisson.exists_solution e g A hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro Kload ρ hρ
  obtain ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, hload, hunique,
    hf, hG, he, hlocal, hphys, hcoord, hweak, hboundary⟩ := hrep Kload ρ hρ
  refine ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, ?_, hload, hunique,
    hf, hG, he, hlocal, hphys, hcoord, hweak, hboundary⟩
  have H (v : DirichletEnergySeminorm.Test I μ) :
      Integrable (fun p ↦ G p (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) p)) μ ∧
      Integrable (fun p ↦ (Kload.val.indicator ρ) p * DirichletEnergySeminorm.fn I μ v p) μ ∧
      (∫ p, G p (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) p) ∂μ) =
        ∫ p, (Kload.val.indicator ρ) p * DirichletEnergySeminorm.fn I μ v p ∂μ := by
    have hind : (fun p ↦ (Kload.val.indicator ρ) p * DirichletEnergySeminorm.fn I μ v p) =
        Kload.val.indicator (fun p ↦ ρ p * DirichletEnergySeminorm.fn I μ v p) := by
      funext p
      by_cases hp : p ∈ Kload.val <;> simp [hp]
    have hi := hρ.integrable_mul (EnergyTestLocalL2.memLp I μ Kload.property v)
    refine ⟨(hphys v).1, ?_, ?_⟩
    · rw [hind]
      exact (integrable_indicator_iff Kload.property.measurableSet).mpr hi
    · rw [hind, integral_indicator Kload.property.measurableSet]
      exact (hphys v).2
  intro c z hz
  obtain ⟨r, ψ, η, δf, D, hr, hδf, hD, hK, _, hKU, hψ, hψc, hψs,
    hη, _, hηs, hone, hrange, _, hflat⟩ := PairInteriorCutoffs.nested (halfSpaceBasis e)
      (ClosableManifold.isOpen_chartU I c) hz
  obtain ⟨B, hB, hBU, hV, hW, hVL, hv, hJ⟩ := hinterior c (Metric.closedBall z (4*r))
    hK hKU ψ hψ hψc hψs
  let q := (BasisPairJacobian.toPair (halfSpaceBasis e)).symm
  let inv := (extChartAt I c).symm
  let R := fun y ↦ RiemannianChartArea.area I (halfSpaceBasis e) c (inv (q y)) * (Kload.val.indicator ρ) (inv (q y))
  obtain ⟨C, δ, hC, hδ, hestimate⟩ := RiemannianInteriorEnergyEstimate.on_cutoffs I (halfSpaceBasis e) c
    ψ (fun x ↦ f (inv x)) G R η z r hr hKU (hψs.trans hKU) hη hηs hrange δf hδf hflat
    (fun n y ↦ ψ (q y)*DirichletEnergySeminorm.fn I μ (u n) (inv (q y)))
    (fun n ↦ (hV n).1) hVL hW hv (fun n i ↦ (hJ i).2.1 n)
    (fun i ↦ (hJ i).1) (fun i ↦ (hJ i).2.2)
    (fun S hS hSU ↦ RiemannianPairLocalL2.source (halfSpaceBasis e).addHaar
      (halfSpaceBasis e) Kload.property hρ c hS hSU)
    (fun S hS hSU i ↦ RiemannianPairLocalL2.flux (halfSpaceBasis e).addHaar
      (halfSpaceBasis e) hweak c hS hSU i)
    (fun φ hφ hc hs ↦ (hcoord c φ hφ hc hs).2.2)
  refine ⟨r, C, δ, hr, hC, hδ, hKU, ?_⟩
  intro k h hh P
  obtain ⟨hi, hb⟩ := hestimate k h hh
  let V := BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r
  let K := BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z (2*r)
  have hVc : IsCompact V := (isCompact_closedBall z r).image (BasisPairJacobian.toPair (halfSpaceBasis e)).continuous
  have hsub : V ⊆ K := image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hEq : EqOn (fun y ↦ η y^2*P y) P V := by
    intro y hy
    simp only [hone y hy, one_pow, one_mul]
  have hiV : IntegrableOn P V volume := (hi.mono_set hsub).congr
    (ae_restrict_of_forall_mem hVc.measurableSet hEq)
  have hnonneg : ∀ y, 0 ≤ η y^2*P y := by
    intro y
    dsimp only [P]
    positivity
  have hm := setIntegral_mono_set hi (Eventually.of_forall hnonneg) (Eventually.of_forall hsub)
  have heq : (∫ y in V, η y^2*P y) = ∫ y in V, P y := setIntegral_congr_fun hVc.measurableSet hEq
  exact ⟨hiV, (heq ▸ hm).trans hb⟩

end SteklovLean.RiemannianEnergyInteriorEstimatePoisson

/-- info: 'SteklovLean.RiemannianEnergyInteriorEstimatePoisson.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyInteriorEstimatePoisson.exists_solution
