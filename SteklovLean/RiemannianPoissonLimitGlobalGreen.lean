module

public import SteklovLean.RiemannianPoissonCorrectionGlobalGreen
public import SteklovLean.RiemannianPoissonRobinLimitPairing
public import SteklovLean.RiemannianDirichletWeakRepresentative
public import SteklovLean.WeakW12PhysicalCarrier

@[expose] public section

/-! # Global Green data directly from the intrinsic Poisson limit

This module removes the remaining representative inputs from the conormal
construction.  Starting with the actual simultaneous collar limits and their
Robin-energy limit, it chooses a genuine first-order carrier, identifies the
Robin correction with its physical Riesz correction, constructs its regular
weak-W22 representative, and returns the unique global physical conormal.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonLimitGlobalGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open RiemannianPoissonW12BoundaryReturn WeakW12Carrier GenuineWeakW22
open RiemannianGlobalBoundaryMeasure
open FullChartBoundaryFinitePeetreAssembly

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev m := (b e).addHaar

/-- Boundary-local second-order Green data retained by the regular Poisson
correction.  In particular, the same compact Green witness carries both the
zero Dirichlet trace and the sourced physical Green formula. -/
def HasLocalBoundaryGreen
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (S : Set M) (rho : M → ℝ) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) : Prop :=
  ∀ (chart : M) (z0 : E), z0 ∈ frontier (range (I e)) →
    z0 ∈ (extChartAt (I e) chart).target →
    ∃ radius : ℝ, 0 < radius ∧
      let T := AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z0)
      OriginalCenteredFixedHessian.OnBall
        (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
        (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          (I e) (b e) chart G i (T.symm x))
        (T z0) radius ∧
      OriginalRobinFixedH2Regularity.FirstTraceOn
        (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
        (fun _ ↦ 0) (T z0) radius ∧
      RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
        (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
        (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          (I e) (b e) chart G i (T.symm x))
        (T z0) radius ∧
      RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
        e chart z0 S rho G
        (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
        (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          (I e) (b e) chart G i (T.symm x))
        (T z0) radius

/-- The complete geometric output carried by the global conormal of a
zero-boundary Poisson correction.  This named predicate lets later assembly
theorems retain the full Green identity without repeating its long list of
weak-W22 representatives and integrability clauses. -/
def HasCorrectionGlobalConormal
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    (C : CountableChartCover (M := M) (I e))
    (S : Set M) (rho : M → ℝ)
    (hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M)
    (w₀ : RobinEnergyCompletion.Space (I e) dA ds) : Prop :=
  ∃ (T : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val))
    (w : DirichletEnergyCompletion.Space (I e) dA)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
      TangentSpace (I e) p →L[ℝ] ℝ)
    (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D)
    (n : Lp ℝ 2 ds),
    (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
      T K (q : DirichletEnergyCompletion.Space (I e) dA) =
        EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
    (∀ K : {K : Set M // IsCompact K},
      f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
        MemLp f 2 (dA.restrict K.val)) ∧
    RobinHarmonicProjection.correction (I e) dA ds hν w₀ = w ∧
    (∀ q : DirichletEnergySeminorm.Test (I e) dA,
      Integrable (fun p ↦ G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
      (∫ p, G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
          ∫ p in S, rho p *
            DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
    WeakFirstChartSemantics.HasWeakDifferential (I e) (m e) (b e) f G ∧
    MemLp (fun p ↦ ‖G p‖) 2 dA ∧
    RiemannianWeakW22CarrierAssembly.IsCarrier
      (I e) (b e) (m e) f G A D z ∧
    HasLocalBoundaryGreen e S rho f G ∧
    ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (S.indicator rho) p * test p) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * test p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) test p) ∂dA) =
        (∫ p, (n : M → ℝ) p * test p ∂ds) +
          ∫ p, (S.indicator rho) p * test p ∂dA

/-- The global correction-conormal package with the local correction data
retained at one prescribed boundary radius.  All fields refer to the same
energy representative, so later harmonic subtraction cannot silently choose
a second correction. -/
def HasCorrectionGlobalConormalAt
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    (C : CountableChartCover (M := M) (I e))
    (S : Set M) (rho : M → ℝ)
    (chart : M) (z0 : E) (radius : ℝ)
    (hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M)
    (w₀ : RobinEnergyCompletion.Space (I e) dA ds) : Prop :=
  ∃ (T : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val))
    (w : DirichletEnergyCompletion.Space (I e) dA)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
      TangentSpace (I e) p →L[ℝ] ℝ)
    (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D)
    (n : Lp ℝ 2 ds),
    (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
      T K (q : DirichletEnergyCompletion.Space (I e) dA) =
        EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
    (∀ K : {K : Set M // IsCompact K},
      f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
        MemLp f 2 (dA.restrict K.val)) ∧
    RobinHarmonicProjection.correction (I e) dA ds hν w₀ = w ∧
    (∀ q : DirichletEnergySeminorm.Test (I e) dA,
      Integrable (fun p ↦ G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
      (∫ p, G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
          ∫ p in S, rho p *
            DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
    WeakFirstChartSemantics.HasWeakDifferential (I e) (m e) (b e) f G ∧
    MemLp (fun p ↦ ‖G p‖) 2 dA ∧
    RiemannianWeakW22CarrierAssembly.IsCarrier
      (I e) (b e) (m e) f G A D z ∧
    HasLocalBoundaryGreen e S rho f G ∧
    RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
      e chart z0 f G radius ∧
    (let T := AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z0);
      RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
          (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z0) radius ∧
        RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
          e chart z0 S rho G
          (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z0) radius) ∧
    RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs
      e S rho chart z0 f G radius ∧
    ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (S.indicator rho) p * test p) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * test p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) test p) ∂dA) =
        (∫ p, (n : M → ℝ) p * test p ∂ds) +
          ∫ p, (S.indicator rho) p * test p ∂dA

/-- The same correction-conormal package with a finite family of prescribed
boundary radii, all attached to the literal common correction fields. -/
def HasCorrectionGlobalConormalAtFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    (C : CountableChartCover (M := M) (I e))
    (S : Set M) (rho : M → ℝ)
    (chart : κ → M) (z0 : κ → E) (radius : κ → ℝ)
    (hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M)
    (w₀ : RobinEnergyCompletion.Space (I e) dA ds) : Prop :=
  ∃ (T : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val))
    (w : DirichletEnergyCompletion.Space (I e) dA)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
      TangentSpace (I e) p →L[ℝ] ℝ)
    (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D)
    (n : Lp ℝ 2 ds),
    (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
      T K (q : DirichletEnergyCompletion.Space (I e) dA) =
        EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
    (∀ K : {K : Set M // IsCompact K},
      f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
        MemLp f 2 (dA.restrict K.val)) ∧
    RobinHarmonicProjection.correction (I e) dA ds hν w₀ = w ∧
    (∀ q : DirichletEnergySeminorm.Test (I e) dA,
      Integrable (fun p ↦ G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
      (∫ p, G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
          ∫ p in S, rho p *
            DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
    WeakFirstChartSemantics.HasWeakDifferential (I e) (m e) (b e) f G ∧
    MemLp (fun p ↦ ‖G p‖) 2 dA ∧
    ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
    RiemannianWeakW22CarrierAssembly.IsCarrier
      (I e) (b e) (m e) f G A D z ∧
    HasLocalBoundaryGreen e S rho f G ∧
    (∀ i, RiemannianPoissonCorrectionGlobalGreen.FixedBoundaryGlobalGreenAt
      e metric S rho f G (chart i) (z0 i) (radius i)) ∧
    ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (S.indicator rho) p * test p) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * test p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) test p) ∂dA) =
        (∫ p, (n : M → ℝ) p * test p ∂ds) +
          ∫ p, (S.indicator rho) p * test p ∂dA

/-- Restrict a common correction package to any reindexed family of the
same prescribed boundary collars.  All analytic witnesses remain literal. -/
theorem HasCorrectionGlobalConormalAtFamily.reindex
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {dA ds : Measure M} [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {C : CountableChartCover (M := M) (I e)} {S : Set M} {rho : M → ℝ}
    {κ ι : Type*} {chart : κ → M} {z0 : κ → E} {radius : κ → ℝ}
    {hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M}
    {w₀ : RobinEnergyCompletion.Space (I e) dA ds}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (h : HasCorrectionGlobalConormalAtFamily e metric dA ds C S rho
      chart z0 radius hν w₀) (σ : ι → κ) :
    HasCorrectionGlobalConormalAtFamily e metric dA ds C S rho
      (fun i ↦ chart (σ i)) (fun i ↦ z0 (σ i))
        (fun i ↦ radius (σ i)) hν w₀ := by
  rcases h with ⟨T, w, f, G, A, D, z, n, hT, hread, hcw, hweak,
    hdiff, hGreg, henergy, hcarrier, hlocal, hfixed, hgreen⟩
  exact ⟨T, w, f, G, A, D, z, n, hT, hread, hcw, hweak,
    hdiff, hGreg, henergy, hcarrier, hlocal, fun i ↦ hfixed (σ i), hgreen⟩


/-- Forgetting the prescribed boundary radius recovers the ordinary global
correction-conormal package with exactly the same witnesses. -/
theorem HasCorrectionGlobalConormalAt.to_hasCorrectionGlobalConormal
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {dA ds : Measure M} [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {C : CountableChartCover (M := M) (I e)}
    {S : Set M} {rho : M → ℝ} {chart : M} {z0 : E} {radius : ℝ}
    {hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M}
    {w₀ : RobinEnergyCompletion.Space (I e) dA ds}
    (h : HasCorrectionGlobalConormalAt
      e dA ds C S rho chart z0 radius hν w₀) :
    HasCorrectionGlobalConormal e dA ds C S rho hν w₀ := by
  rcases h with ⟨T, w, f, G, A, D, z, n, hT, hread, hcw, hweak,
    hdiff, hGreg, hcarrier, hlocal, _hfixed, _hfixedGreen,
    _hfixedCutoffs, hn⟩
  exact ⟨T, w, f, G, A, D, z, n, hT, hread, hcw, hweak,
    hdiff, hGreg, hcarrier, hlocal, hn⟩

/-- The actual joint Poisson collar limit and its Robin-energy limit produce
the regular zero-boundary correction together with its global physical
`L²` conormal and Green identity.  No carrier, correction, or physical
representative is supplied by the caller. -/
theorem exists_correction_global_conormal
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2)
      (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
      (g : Data r (3 / 2))
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (w₀ : RobinEnergyCompletion.Space (I e) dA ds)
      (hu : Tendsto
        (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
        atTop (𝓝 u))
      (hv : Tendsto
        (familySum e (m e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
        atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
          (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u)))
      (hw : Tendsto (fun N ↦
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 w₀)),
      let native := MS.mu0 (M := M) (I e) (m e) (b e)
        (fun _ : M ↦ 1) (0 + 2)
      let lap := RiemannianCompatibleWeakW22.laplacian
        (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) u
      let rho : M → ℝ := fun p ↦
        -((show Lp ℝ 2 native from lap) : M → ℝ) p
      ∃ (T : ∀ K : {K : Set M // IsCompact K},
          DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
            Lp ℝ 2 (dA.restrict K.val))
        (w : DirichletEnergyCompletion.Space (I e) dA)
        (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
          TangentSpace (I e) p →L[ℝ] ℝ)
        (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D)
        (n : Lp ℝ 2 ds),
        (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
          T K (q : DirichletEnergyCompletion.Space (I e) dA) =
            EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
            MemLp f 2 (dA.restrict K.val)) ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ = w ∧
        (∀ q : DirichletEnergySeminorm.Test (I e) dA,
          Integrable (fun p ↦ G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
          (∫ p, G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
              ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
                rho p * DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
        WeakFirstChartSemantics.HasWeakDifferential
          (I e) (m e) (b e) f G ∧
        MemLp (fun p ↦ ‖G p‖) 2 dA ∧
        RiemannianWeakW22CarrierAssembly.IsCarrier
          (I e) (b e) (m e) f G A D z ∧
        HasLocalBoundaryGreen e
          (finiteBoundaryCompactRegion e C P).carrier rho f G ∧
        ∀ {test : M → ℝ},
          ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
          Integrable (fun p ↦ G p (ContGrad.grad (I e) test p)) dA ∧
          Integrable (fun p ↦
            ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
              test p) dA ∧
          Integrable (fun p ↦ (n : M → ℝ) p * test p) ds ∧
          (∫ p, G p (ContGrad.grad (I e) test p) ∂dA) =
            (∫ p, (n : M → ℝ) p * test p ∂ds) +
              ∫ p,
                ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
                  test p ∂dA := by
  intro instMetric instContinuous instContMDiff dA instFinite ds instDsFinite
    r P Q R hE a ha scale g u w₀ hu hv hw native lap rho
  obtain ⟨v, hvu⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk v :
    WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvu
  have hv' : Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    rw [hvu]
    exact hv
  have hmk : Tendsto (fun N ↦ SeparationQuotient.mk
      (familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    change Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v))
    exact hv'
  have hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA :=
    (WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto
      (I e) (m e) (b e)
      (fun N ↦ familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) v hmk).1
  have hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M := by
    change ∀ᵐ p ∂boundaryMeasure e C metric hb, p ∈ (I e).boundary M
    rw [← (boundaryMeasure_spec e C metric hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  let c := RobinHarmonicProjection.correction (I e) dA ds hν w₀
  have hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
      (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG := by
    exact RiemannianPoissonRobinLimitPairing.correction_eq_limit
      e (m e) C P Q R ds hν a ha scale g v w₀ hv' hw
  obtain ⟨_L, _hL, hrep⟩ :=
    RiemannianDirichletWeakRepresentative.exists_representative
      e metric C hb hcomponent
  obtain ⟨fc, Gc, _hfc, _hGc, _hnorm, _hlocal, hpair, _hweak⟩ := hrep c
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocalGreen,
      hdiff, hGreg, hcarrier, n, hn⟩ :=
    RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal
      e metric C hb hcomponent P Q R hE a ha scale g u v hu hvu hG c Gc hc hpair
      hM
  refine ⟨T, w, f, G, A, D, z, n, hT, hread, ?_, hweak, hdiff, hGreg,
    hcarrier, hlocalGreen, hn⟩
  exact (show RobinHarmonicProjection.correction (I e) dA ds hν w₀ = c from rfl).trans hcw


/-- At a fixed boundary chart point, the actual joint collar limit produces
one regular correction whose prescribed local radius, all local Green data,
and global physical conormal are retained by the same representative. -/
theorem exists_correction_global_conormal_at_fixed_boundary
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    (chart : M) (z0 : E) (hz : z0 ∈ frontier (range (I e)))
    (hzT : z0 ∈ (extChartAt (I e) chart).target) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ radius : ℝ, 0 < radius ∧
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2)
      (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
      (g : Data r (3 / 2))
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (w₀ : RobinEnergyCompletion.Space (I e) dA ds)
      (hu : Tendsto
        (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
        atTop (𝓝 u))
      (hv : Tendsto
        (familySum e (m e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
        atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
          (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u)))
      (hw : Tendsto (fun N ↦
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 w₀)),
      let native := MS.mu0 (M := M) (I e) (m e) (b e)
        (fun _ : M ↦ 1) (0 + 2)
      let lap := RiemannianCompatibleWeakW22.laplacian
        (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) u
      let rho : M → ℝ := fun p ↦
        -((show Lp ℝ 2 native from lap) : M → ℝ) p
      HasCorrectionGlobalConormalAt e dA ds C
        (finiteBoundaryCompactRegion e C P).carrier rho chart z0 radius
        (by
          change ∀ᵐ p ∂boundaryMeasure e C metric hb,
            p ∈ (I e).boundary M
          rw [← (boundaryMeasure_spec e C metric hb).2.1]
          exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContMDiff dA instFinite ds instDsFinite
  obtain ⟨radius, hradius, hglobal⟩ :=
    RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary
      e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u w₀ hu hv hw native lap rho
  obtain ⟨v, hvu⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk v :
    WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvu
  have hv' : Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    rw [hvu]
    exact hv
  have hmk : Tendsto (fun N ↦ SeparationQuotient.mk
      (familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    change Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v))
    exact hv'
  have hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA :=
    (WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto
      (I e) (m e) (b e)
      (fun N ↦ familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) v hmk).1
  have hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M := by
    change ∀ᵐ p ∂boundaryMeasure e C metric hb, p ∈ (I e).boundary M
    rw [← (boundaryMeasure_spec e C metric hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  let c := RobinHarmonicProjection.correction (I e) dA ds hν w₀
  have hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
      (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG := by
    exact RiemannianPoissonRobinLimitPairing.correction_eq_limit
      e (m e) C P Q R ds hν a ha scale g v w₀ hv' hw
  obtain ⟨_L, _hL, hrep⟩ :=
    RiemannianDirichletWeakRepresentative.exists_representative
      e metric C hb hcomponent
  obtain ⟨fc, Gc, _hfc, _hGc, _hnorm, _hlocal, hpair, _hweak⟩ := hrep c
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocalGreen,
      hdiff, hGreg, hcarrier, hfixed, hfixedGreen, hfixedCutoffs, n, hn⟩ :=
    hglobal P Q R hE a ha scale g u v hu hvu hG c Gc hc hpair hM
  refine ⟨T, w, f, G, A, D, z, n, hT, hread, ?_, hweak, hdiff, hGreg,
    hcarrier, hlocalGreen, hfixed, hfixedGreen, hfixedCutoffs, hn⟩
  exact (show RobinHarmonicProjection.correction (I e) dA ds hν w₀ = c from rfl).trans hcw

/-- Finite-family form of the actual collar-limit correction package. -/
theorem exists_correction_global_conormal_at_fixed_boundary_family
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    (chart : κ → M) (z0 : κ → E)
    (hz : ∀ i, z0 i ∈ frontier (range (I e)))
    (hzT : ∀ i, z0 i ∈ (extChartAt (I e) (chart i)).target) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ radius : κ → ℝ, (∀ i, 0 < radius i) ∧
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2)
      (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
      (g : Data r (3 / 2))
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (w₀ : RobinEnergyCompletion.Space (I e) dA ds)
      (hu : Tendsto
        (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
        atTop (𝓝 u))
      (hv : Tendsto
        (familySum e (m e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
        atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
          (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u)))
      (hw : Tendsto (fun N ↦
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 w₀)),
      let native := MS.mu0 (M := M) (I e) (m e) (b e)
        (fun _ : M ↦ 1) (0 + 2)
      let lap := RiemannianCompatibleWeakW22.laplacian
        (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) u
      let rho : M → ℝ := fun p ↦
        -((show Lp ℝ 2 native from lap) : M → ℝ) p
      HasCorrectionGlobalConormalAtFamily e metric dA ds C
        (finiteBoundaryCompactRegion e C P).carrier rho chart z0 radius
        (by
          change ∀ᵐ p ∂boundaryMeasure e C metric hb,
            p ∈ (I e).boundary M
          rw [← (boundaryMeasure_spec e C metric hb).2.1]
          exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  obtain ⟨radius, hradius, hglobal⟩ :=
    RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary_family
      e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u w₀ hu hv hw native lap rho
  obtain ⟨v, hvu⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk v :
    WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvu
  have hv' : Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    rw [hvu]
    exact hv
  have hmk : Tendsto (fun N ↦ SeparationQuotient.mk
      (familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
      atTop (𝓝 (SeparationQuotient.mk v)) := by
    change Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk v))
    exact hv'
  have hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA :=
    (WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto
      (I e) (m e) (b e)
      (fun N ↦ familySumWeak e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) v hmk).1
  have hν : ∀ᵐ p ∂ds, p ∈ (I e).boundary M := by
    change ∀ᵐ p ∂boundaryMeasure e C metric hb, p ∈ (I e).boundary M
    rw [← (boundaryMeasure_spec e C metric hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  let c := RobinHarmonicProjection.correction (I e) dA ds hν w₀
  have hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
      (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG := by
    exact RiemannianPoissonRobinLimitPairing.correction_eq_limit
      e (m e) C P Q R ds hν a ha scale g v w₀ hv' hw
  obtain ⟨_L, _hL, hrep⟩ :=
    RiemannianDirichletWeakRepresentative.exists_representative
      e metric C hb hcomponent
  obtain ⟨fc, Gc, _hfc, _hGc, _hnorm, _hlocal, hpair, _hweak⟩ := hrep c
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak,
      hlocalGreen, hdiff, hGreg, henergy, hcarrier, hfixed, n, hn⟩ :=
    hglobal P Q R hE a ha scale g u v hu hvu hG c Gc hc hpair hM
  refine ⟨T, w, f, G, A, D, z, n, hT, hread, ?_, hweak, hdiff,
    hGreg, henergy, hcarrier, hlocalGreen, hfixed, hn⟩
  exact (show RobinHarmonicProjection.correction (I e) dA ds hν w₀ = c from rfl).trans hcw


end SteklovLean.RiemannianPoissonLimitGlobalGreen

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt.to_hasCorrectionGlobalConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt.to_hasCorrectionGlobalConormal

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily.reindex

/-- info: 'SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary_family
