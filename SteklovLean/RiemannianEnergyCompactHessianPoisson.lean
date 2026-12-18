module

public import SteklovLean.RiemannianEnergyBoundaryHessianPoisson
public import SteklovLean.BoundaryHalfBallNeighborhood

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianEnergyCompactHessianPoisson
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

set_option maxHeartbeats 1000000 in
/-- The intrinsic energy solution retains the same scalar, gradient, approximation,
interior Hessian and trace data, and its same glued Hessian has physical L2 norm
on every compact, including compacts crossing the boundary. -/
theorem exists_solution
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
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
              WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 volume
                ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair (halfSpaceBasis e)).symm)
                (RiemannianInteriorEnergyEstimate.raw_first I (halfSpaceBasis e) c G i) (J i k)
                (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e i))
                (BasisPairJacobian.toPair (halfSpaceBasis e) (halfSpaceBasis e k))
                (BasisPairJacobian.toPair (halfSpaceBasis e) '' Metric.closedBall z r)) ∧
        (∀ c ∈ (I).interior M, ∃ r : ℝ, 0 < r ∧
          let S := Metric.ball (extChartAt I c c) r
          let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
          ∃ J : Fin 2 → Fin 2 → E → ℝ,
            IsOpen U ∧ c ∈ U ∧ U ⊆ (I).interior M ∧
            (∀ p ∈ U, p ∈ (chartAt (EuclideanHalfSpace 2) c).source ∧ extChartAt I c p ∈ S ∧
              extChartAt I c p ∈ interior (range I)) ∧
            ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (halfSpaceBasis e).addHaar
              (ClosableManifold.chartRep I c f)
              (InvariantFieldChartLimits.gradientFieldChartReading I (halfSpaceBasis e) c G i)
              (J i k) (halfSpaceBasis e i) (halfSpaceBasis e k) S) ∧
        (Nonempty ((I).interior M) →
    ∃ (c : ℕ → M) (r : ℕ → ℝ) (J : ℕ → Fin 2 → Fin 2 → E → ℝ),
      (∀ n, 0 < r n ∧
        let S := Metric.ball (extChartAt I (c n) (c n)) (r n)
        let U := (extChartAt I (c n)).source ∩ (extChartAt I (c n)) ⁻¹' S
        IsOpen U ∧ c n ∈ U ∧ U ⊆ (I).interior M ∧
        (∀ p ∈ U, p ∈ (chartAt (EuclideanHalfSpace 2) (c n)).source ∧ extChartAt I (c n) p ∈ S ∧
          extChartAt I (c n) p ∈ interior (range I)) ∧
        ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (halfSpaceBasis e).addHaar
          (ClosableManifold.chartRep I (c n) f)
          (InvariantFieldChartLimits.gradientFieldChartReading I (halfSpaceBasis e) (c n) G i)
          (J n i k) ((halfSpaceBasis e) i) ((halfSpaceBasis e) k) S) ∧
      ∀ p ∈ (I).interior M, ∃ n, p ∈ (extChartAt I (c n)).source ∩
        (extChartAt I (c n)) ⁻¹' Metric.ball (extChartAt I (c n) (c n)) (r n)) ∧
        (∃ A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
          RiemannianInteriorHessian.Represents I (halfSpaceBasis e) (halfSpaceBasis e).addHaar f G A ∧
            (∀ p, p ∉ (I).interior M → A p = 0) ∧
            (∀ c ∈ (I).interior M, ∃ K : Set M, IsCompact K ∧ K ⊆ (I).interior M ∧
              (∃ V : Set M, IsOpen V ∧ c ∈ V ∧ V ⊆ K) ∧
              MemLp (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm («I» := I)
                (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A)
                2 (μ.restrict K)) ∧
            (∀ (c : M) (z : E), z ∈ frontier (range I) → z ∈ (extChartAt I c).target →
              ∃ r : ℝ, 0 < r ∧
                let T := affine (coordinateFrame e) (-coordinateFrame e z)
                OriginalCenteredFixedHessian.OnBall
                  (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
                  (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                    I (halfSpaceBasis e) c G i (T.symm x))
                  (T z) r ∧
                MemLp (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm («I» := I)
                  (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A) 2
                  (μ.restrict ((extChartAt I c).symm '' (T.symm ''
                    (Metric.closedBall (T z) r ∩ upperHalfPlane)))) ∧
                let Km := T.symm '' (Metric.closedBall (T z) r ∩ upperHalfPlane)
                IsCompact Km ∧ Km ⊆ (extChartAt I c).target ∧
                ∃ (O : Set E) (J : Fin 2 → Fin 2 → E → ℝ), IsOpen O ∧
                  Km ∩ interior (range I) ⊆ O ∧
                  (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 (halfSpaceBasis e).addHaar
                    (ClosableManifold.chartRep I c f)
                    (InvariantFieldChartLimits.gradientFieldChartReading I (halfSpaceBasis e) c G i)
                    (J i j) (halfSpaceBasis e i) (halfSpaceBasis e j) O) ∧
                  ∀ i j, MemLp (fun p ↦ A p (chartFrameFib I c p (halfSpaceBasis e i))
                    (chartFrameFib I c p (halfSpaceBasis e j))) 2
                    (μ.restrict ((extChartAt I c).symm '' Km))) ∧
            let N := WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm («I» := I)
              (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A
            (LocallyIntegrable (fun p ↦ (N p)^2) μ ∧ AEStronglyMeasurable N μ ∧
              ∀ K : Set M, IsCompact K → MemLp N 2 (μ.restrict K)) ∧
              LocallyIntegrableOn (fun p ↦ (N p)^2) ((I).interior M) μ ∧
              AEStronglyMeasurable N (μ.restrict ((I).interior M)) ∧
              ∀ K : Set M, IsCompact K → K ⊆ (I).interior M → MemLp N 2 (μ.restrict K)) ∧
        (∀ (c : M) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ (z : E) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          tsupport ψ ∩ range I ⊆ K → z ∈ frontier (range I) →
          let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
          let r := (extChartAt I c).symm
          let V := scalar e c ψ z f
          let J := fun i y ↦ ψ (q y) * G (r (q y))
            (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i (r (q y))) +
            fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f (r (q y))
        (∀ n, ContDiffOn ℝ 1 (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) upperHalfPlane ∧
          HasCompactSupport (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) ∧
          (∀ t, scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n)) (boundaryPoint t) = 0) ∧
          MemLp (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) 2 (volume.restrict upperHalfPlane)) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n)) y - V y)
          2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) ∧
        ∀ i, (∀ n, MemLp (HalfSpaceWithinGreen.withinPartial
            (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) i) 2 (volume.restrict upperHalfPlane)) ∧
          Tendsto (fun n ↦ (eLpNorm (fun y ↦ HalfSpaceWithinGreen.withinPartial
            (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) i y - J i y)
            2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) ∧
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
    RiemannianEnergyBoundaryHessianPoisson.exists_solution e g Aatlas hb hcomponent
  refine ⟨T, hT, ?_⟩
  intro Kload ρ hρ
  obtain ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, hestimate, hsecond,
    hpatch, hcountable, hhessian, hboundaryApprox, hload, hunique, hf, hG, he, hlocal,
    hphys, hcoord, hweak, hboundary⟩ := hrep Kload ρ hρ
  refine ⟨w, f, G, u, hu, hdiff, hconv, hhaar, hscalar, hinterior, hestimate, hsecond,
    hpatch, hcountable, ?_, hboundaryApprox, hload, hunique, hf, hG, he, hlocal,
    hphys, hcoord, hweak, hboundary⟩
  obtain ⟨A, hA, hAzero, hAinterior, hAboundary, hArest⟩ := hhessian
  refine ⟨A, hA, hAzero, hAinterior, hAboundary, ?_, hArest⟩
  exact BoundaryHalfBallNeighborhood.on_compacts e μ _ (fun _ ↦ Real.sqrt_nonneg _)
    hAinterior (fun c z hz hzT ↦ by
      obtain ⟨r, hr, _hOnBall, hL, hdata⟩ := hAboundary c z hz hzT
      exact ⟨r, hr, hL⟩)

end SteklovLean.RiemannianEnergyCompactHessianPoisson

/-- info: 'SteklovLean.RiemannianEnergyCompactHessianPoisson.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactHessianPoisson.exists_solution
