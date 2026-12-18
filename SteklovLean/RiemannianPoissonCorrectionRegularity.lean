module

public import SteklovLean.RiemannianPoissonCorrectionEquation
public import SteklovLean.RiemannianEnergyCarrierPoisson
public import SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen
public import SteklovLean.RiemannianFixedZeroTracePoissonGreen

@[expose] public section

/-! # Intrinsic W22 regularity of the Poisson correction

The completed collar Laplacian is a compactly supported physical L2 load.
The zero-boundary correction already satisfies the corresponding weak
Poisson equation, so uniqueness identifies it with the regular intrinsic
energy solution and transfers that solution's weak-W22 carrier.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonCorrectionRegularity

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12Carrier WeakW12Carrier
open FullChartBoundaryFinitePeetreAssembly
open GenuineWeakW22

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

/-- The actual Dirichlet correction attached to a collar W22 limit has the
same intrinsic regular carrier as the compact-load Poisson solution. -/
theorem exists_regular_carrier
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) :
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
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2)
      (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
      (g : Data r (3 / 2))
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (v : Carrier (I e) (m e) (b e) (fun _ : M ↦ 1) 0)
      (hu : Tendsto
        (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
        atTop (𝓝 u))
      (hv : (SeparationQuotient.mk v :
          WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u)
      (hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA)
      (c : DirichletEnergyCompletion.Space (I e) dA)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
        (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG)
      (hpair : ∀ q : DirichletEnergySeminorm.Test (I e) dA,
        Integrable (fun p ↦ Gc p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
        inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
          ∫ p, Gc p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA),
      let native := MS.mu0 (M := M) (I e) (m e) (b e)
        (fun _ : M ↦ 1) (0 + 2)
      let lap := RiemannianCompatibleWeakW22.laplacian
        (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) u
      let rho : M → ℝ := fun p ↦
        -((show Lp ℝ 2 native from lap) : M → ℝ) p
      Nonempty M →
      ∃ (T : ∀ K : {K : Set M // IsCompact K},
          DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
            Lp ℝ 2 (dA.restrict K.val))
        (w : DirichletEnergyCompletion.Space (I e) dA)
        (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
          TangentSpace (I e) p →L[ℝ] ℝ)
        (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D),
        (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
          T K (q : DirichletEnergyCompletion.Space (I e) dA) =
            EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
            MemLp f 2 (dA.restrict K.val)) ∧
        c = w ∧
        (∀ q : DirichletEnergySeminorm.Test (I e) dA,
          Integrable (fun p ↦ G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
          (∫ p, G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
              ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
                rho p * DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
        (∀ (chart : M) (z0 : E), z0 ∈ frontier (range (I e)) →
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
              e chart z0 (finiteBoundaryCompactRegion e C P).carrier rho G
              (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                (I e) (b e) chart G i (T.symm x))
              (T z0) radius) ∧
        WeakFirstChartSemantics.HasWeakDifferential
          (I e) (m e) (b e) f G ∧
        MemLp (fun p ↦ ‖G p‖) 2 dA ∧
        RiemannianWeakW22CarrierAssembly.IsCarrier
          (I e) (b e) (m e) f G A D z := by
  intro instMetric instContinuous instContMDiff dA instFinite r P Q R hE a ha scale g
    u v hu hv hG c Gc hc hpair native lap rho hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  have hcompact := RiemannianPoissonCorrectionEquation.representative_compact_poisson_equation
    e C P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
  have hcLoad (q : DirichletEnergySeminorm.Test (I e) dA) :
      inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
        ∫ p in K.carrier, rho p *
          DirichletEnergySeminorm.fn (I e) dA q p ∂dA := by
    exact (hpair q).2.trans (hcompact q).2
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hpairing, hboundary,
    hdiff, hG, hcarrier⟩ :=
    RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing
      e metric C hb hcomponent ⟨K.carrier, K.isCompact_carrier⟩ rho hrho c hcLoad hM
  refine ⟨T, w, f, G, A, D, z, hT, hread, hcw, hpairing, ?_, hdiff, hG, hcarrier⟩
  intro chart z0 hz hzT
  obtain ⟨radius, hradius, hH2, htrace⟩ := hboundary chart z0 hz hzT
  refine ⟨radius, hradius, hH2, htrace, ?_⟩
  have hcenter :
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z0)) z0 = 0 := by
    simp [AffineHaarWeakTransport.affine_apply]
  have hgreen := RiemannianFixedZeroTraceConormal.exists_green_conormal
    e chart z0 hz hzT hcenter hradius hH2 htrace
  refine ⟨hgreen, ?_⟩
  exact RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
    e metric K.carrier K.isCompact_carrier rho hrho chart z0 hz hzT G hpairing
      (fun _ _ ↦ rfl) rfl hgreen

/-- At a fixed boundary chart point, the radius for the actual collar
Laplacian correction can be selected before the finite plateau family, its
boundary datum, and the resulting compactly supported load.  The returned
energy solution, weak-W²,² carrier, zero trace, and the two Green packets
all use that same preselected radius. -/
theorem exists_regular_carrier_at_fixed_boundary
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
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
        (v : Carrier (I e) (m e) (b e) (fun _ : M ↦ 1) 0)
        (hu : Tendsto
          (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
          atTop (𝓝 u))
        (hv : (SeparationQuotient.mk v :
            WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
          RiemannianCompatibleWeakToW12.toWeak
            (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) u)
        (hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA)
        (c : DirichletEnergyCompletion.Space (I e) dA)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
          (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG)
        (hpair : ∀ q : DirichletEnergySeminorm.Test (I e) dA,
          Integrable (fun p ↦ Gc p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
          inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
            ∫ p, Gc p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA),
        let native := MS.mu0 (M := M) (I e) (m e) (b e)
          (fun _ : M ↦ 1) (0 + 2)
        let lap := RiemannianCompatibleWeakW22.laplacian
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u
        let rho : M → ℝ := fun p ↦
          -((show Lp ℝ 2 native from lap) : M → ℝ) p
        Nonempty M →
        ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
            DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
              Lp ℝ 2 (dA.restrict K.val))
          (w : DirichletEnergyCompletion.Space (I e) dA)
          (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
          (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
            TangentSpace (I e) p →L[ℝ] ℝ)
          (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D),
          (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
            Tread K (q : DirichletEnergyCompletion.Space (I e) dA) =
              EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[dA.restrict K.val] (Tread K w : M → ℝ) ∧
              MemLp f 2 (dA.restrict K.val)) ∧
          c = w ∧
          (∀ q : DirichletEnergySeminorm.Test (I e) dA,
            Integrable (fun p ↦ G p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
            (∫ p, G p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
                ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
                  rho p * DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
          (∀ (chart' : M) (z' : E), z' ∈ frontier (range (I e)) →
            z' ∈ (extChartAt (I e) chart').target →
            ∃ r' : ℝ, 0 < r' ∧
              let T := AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z')
              OriginalCenteredFixedHessian.OnBall
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r' ∧
              OriginalRobinFixedH2Regularity.FirstTraceOn
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun _ ↦ 0) (T z') r' ∧
              RiemannianFixedZeroTraceConormal.GreenConormalOn e chart' z'
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r' ∧
              RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
                e chart' z' (finiteBoundaryCompactRegion e C P).carrier rho G
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r') ∧
          WeakFirstChartSemantics.HasWeakDifferential
            (I e) (m e) (b e) f G ∧
          MemLp (fun p ↦ ‖G p‖) 2 dA ∧
          RiemannianWeakW22CarrierAssembly.IsCarrier
            (I e) (b e) (m e) f G A D z ∧
          RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
            e chart z0 f G radius ∧
          let T := AffineHaarWeakTransport.affine
            (FullChartAffineWeakJet.coordinateFrame e)
            (-FullChartAffineWeakJet.coordinateFrame e z0)
          RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z0) radius ∧
          RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
            e chart z0 (finiteBoundaryCompactRegion e C P).carrier rho G
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z0) radius := by
  intro instMetric instContinuous instContMDiff dA instFinite
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary
        e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
    native lap rho hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  have hcompact :=
    RiemannianPoissonCorrectionEquation.representative_compact_poisson_equation
      e C P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
  have hcLoad (q : DirichletEnergySeminorm.Test (I e) dA) :
      inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
        ∫ p in K.carrier, rho p *
          DirichletEnergySeminorm.fn (I e) dA q p ∂dA := by
    exact (hpair q).2.trans (hcompact q).2
  obtain ⟨Tread, w, f, G, A, D, z, hTread, hread, hcw, hphysical,
    hboundary, hdiff, hGreg, hcarrier, hfixed, hgreen, hpoisson⟩ :=
    hfamily ⟨K.carrier, K.isCompact_carrier⟩ rho hrho c hcLoad hM
  have hlocal : ∀ (chart' : M) (z' : E),
      z' ∈ frontier (range (I e)) →
      z' ∈ (extChartAt (I e) chart').target →
      ∃ r' : ℝ, 0 < r' ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun _ ↦ 0) (T z') r' ∧
        RiemannianFixedZeroTraceConormal.GreenConormalOn e chart' z'
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' ∧
        RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
          e chart' z' K.carrier rho G
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' := by
    intro chart' z' hz' hzT'
    obtain ⟨r', hr', hH2, htrace⟩ := hboundary chart' z' hz' hzT'
    refine ⟨r', hr', hH2, htrace, ?_⟩
    have hcenter :
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')) z' = 0 := by
      simp [AffineHaarWeakTransport.affine_apply]
    have hgreen' := RiemannianFixedZeroTraceConormal.exists_green_conormal
      e chart' z' hz' hzT' hcenter hr' hH2 htrace
    refine ⟨hgreen', ?_⟩
    exact RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
      e metric K.carrier K.isCompact_carrier rho hrho chart' z' hz' hzT' G
        hphysical (fun _ _ ↦ rfl) rfl hgreen'
  exact ⟨Tread, w, f, G, A, D, z, hTread, hread, hcw, hphysical,
    hlocal, hdiff, hGreg, hcarrier, hfixed, hgreen, hpoisson⟩

/-- Finite-family fixed-radius regularity for one collar correction. -/
theorem exists_regular_carrier_at_fixed_boundary_family
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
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
        (v : Carrier (I e) (m e) (b e) (fun _ : M ↦ 1) 0)
        (hu : Tendsto
          (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
          atTop (𝓝 u))
        (hv : (SeparationQuotient.mk v :
            WeakW12.Space (I e) (m e) (b e) (fun _ : M ↦ 1) 0) =
          RiemannianCompatibleWeakToW12.toWeak
            (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) u)
        (hG : MemLp (fun p ↦ ‖(raw (I e) (m e) (b e) v).2 p‖) 2 dA)
        (c : DirichletEnergyCompletion.Space (I e) dA)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (hc : c = EnergyGradientLoad.correction (I e) (m e) (b e)
          (WeakW12Carrier.data (I e) (m e) (b e) v).weak hG)
        (hpair : ∀ q : DirichletEnergySeminorm.Test (I e) dA,
          Integrable (fun p ↦ Gc p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
          inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
            ∫ p, Gc p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA),
        let native := MS.mu0 (M := M) (I e) (m e) (b e)
          (fun _ : M ↦ 1) (0 + 2)
        let lap := RiemannianCompatibleWeakW22.laplacian
          (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u
        let rho : M → ℝ := fun p ↦
          -((show Lp ℝ 2 native from lap) : M → ℝ) p
        Nonempty M →
        ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
            DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
              Lp ℝ 2 (dA.restrict K.val))
          (w : DirichletEnergyCompletion.Space (I e) dA)
          (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
          (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
            TangentSpace (I e) p →L[ℝ] ℝ)
          (D : WeakW22Atlas (M := M) (I e)) (z : WeakW22Raw (I e) D),
          (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
            Tread K (q : DirichletEnergyCompletion.Space (I e) dA) =
              EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[dA.restrict K.val] (Tread K w : M → ℝ) ∧
              MemLp f 2 (dA.restrict K.val)) ∧
          c = w ∧
          (∀ q : DirichletEnergySeminorm.Test (I e) dA,
            Integrable (fun p ↦ G p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
            (∫ p, G p (ContGrad.grad (I e)
              (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
                ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
                  rho p * DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
          (∀ (chart' : M) (z' : E), z' ∈ frontier (range (I e)) →
            z' ∈ (extChartAt (I e) chart').target →
            ∃ r' : ℝ, 0 < r' ∧
              let T := AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z')
              OriginalCenteredFixedHessian.OnBall
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r' ∧
              OriginalRobinFixedH2Regularity.FirstTraceOn
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun _ ↦ 0) (T z') r' ∧
              RiemannianFixedZeroTraceConormal.GreenConormalOn e chart' z'
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r' ∧
              RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
                e chart' z' (finiteBoundaryCompactRegion e C P).carrier rho G
                (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  (I e) (b e) chart' G i (T.symm x))
                (T z') r') ∧
          WeakFirstChartSemantics.HasWeakDifferential
            (I e) (m e) (b e) f G ∧
          MemLp (fun p ↦ ‖G p‖) 2 dA ∧
          ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
          RiemannianWeakW22CarrierAssembly.IsCarrier
            (I e) (b e) (m e) f G A D z ∧
          ∀ i, RiemannianEnergyFixedBoundaryCarrierGreen.FixedBoundaryGreenAt
            e metric (finiteBoundaryCompactRegion e C P).carrier rho f G
              (chart i) (z0 i) (radius i) := by
  intro instMetric instContinuous instContMDiff dA instFinite
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary_family
      e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
    native lap rho hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  have hcompact :=
    RiemannianPoissonCorrectionEquation.representative_compact_poisson_equation
      e C P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
  have hcLoad (q : DirichletEnergySeminorm.Test (I e) dA) :
      inner ℝ c (q : DirichletEnergyCompletion.Space (I e) dA) =
        ∫ p in K.carrier, rho p *
          DirichletEnergySeminorm.fn (I e) dA q p ∂dA := by
    exact (hpair q).2.trans (hcompact q).2
  obtain ⟨Tread, w, f, G, A, D, z, hTread, hread, hcw, hphysical,
      hboundary, hdiff, hGreg, henergy, hcarrier, hfixed⟩ :=
    hfamily ⟨K.carrier, K.isCompact_carrier⟩ rho hrho c hcLoad hM
  have hlocal : ∀ (chart' : M) (z' : E),
      z' ∈ frontier (range (I e)) →
      z' ∈ (extChartAt (I e) chart').target →
      ∃ r' : ℝ, 0 < r' ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun _ ↦ 0) (T z') r' ∧
        RiemannianFixedZeroTraceConormal.GreenConormalOn e chart' z'
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' ∧
        RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
          e chart' z' K.carrier rho G
          (fun x ↦ f ((extChartAt (I e) chart').symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart' G i (T.symm x))
          (T z') r' := by
    intro chart' z' hz' hzT'
    obtain ⟨r', hr', hH2, htrace⟩ := hboundary chart' z' hz' hzT'
    refine ⟨r', hr', hH2, htrace, ?_⟩
    have hcenter :
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')) z' = 0 := by
      simp [AffineHaarWeakTransport.affine_apply]
    have hgreen' := RiemannianFixedZeroTraceConormal.exists_green_conormal
      e chart' z' hz' hzT' hcenter hr' hH2 htrace
    refine ⟨hgreen', ?_⟩
    exact RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
      e metric K.carrier K.isCompact_carrier rho hrho chart' z' hz' hzT' G
        hphysical (fun _ _ ↦ rfl) rfl hgreen'
  exact ⟨Tread, w, f, G, A, D, z, hTread, hread, hcw, hphysical,
    hlocal, hdiff, hGreg, henergy, hcarrier, hfixed⟩

end SteklovLean.RiemannianPoissonCorrectionRegularity

/-- info: 'SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier

/-- info: 'SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary_family
