module

public import SteklovLean.RiemannianPoissonGlobalGreen

@[expose] public section

/-! # Global Green identity for the actual Poisson correction

This module composes the regular carrier of the collar Poisson correction with
the finite physical conormal assembly.  The resulting conormal belongs to the
actual correction and satisfies the global physical Green identity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonCorrectionGlobalGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12Carrier WeakW12Carrier
open FullChartBoundaryFinitePeetreAssembly
open GenuineWeakW22 RiemannianGlobalBoundaryMeasure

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

/-- The collar Poisson correction admits a global physical `L²` conormal.
The returned carrier is the regular carrier of the actual energy correction,
and its conormal satisfies Green's formula for every compact `C²` test. -/
theorem exists_regular_carrier_with_global_conormal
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
    let ds := boundaryMeasure e C metric hb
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
          (I e) (b e) (m e) f G A D z ∧
        ∃ n : Lp ℝ 2 ds, ∀ {test : M → ℝ},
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
  intro instMetric instContinuous instContMDiff dA instFinite ds r P Q R hE a ha
    scale g u v hu hv hG c Gc hc hpair native lap rho hM
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal, hdiff,
    hG', hcarrier⟩ :=
    RiemannianPoissonCorrectionRegularity.exists_regular_carrier
      e metric C hb hcomponent P Q R hE a ha scale g u v hu hv hG c Gc hc hpair hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  obtain ⟨n, hn⟩ :=
    RiemannianPoissonGlobalGreen.exists_global_conormal_green
      e metric C hb K.isCompact_carrier hrho f hlocal hweak
  exact ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal, hdiff,
    hG', hcarrier, n, hn⟩


/-- At a fixed boundary chart point, choose a regular collar correction at a
radius independent of the later plateau data and assemble the global physical
`L²` conormal for that same representative. -/
theorem exists_regular_carrier_with_global_conormal_at_fixed_boundary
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
    let ds := boundaryMeasure e C metric hb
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
          (I e) (b e) (m e) f G A D z ∧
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
              e chart z0 (finiteBoundaryCompactRegion e C P).carrier rho G
              (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                (I e) (b e) chart G i (T.symm x))
              (T z0) radius) ∧
        RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs
          e (finiteBoundaryCompactRegion e C P).carrier
            rho chart z0 f G radius ∧
        ∃ n : Lp ℝ 2 ds, ∀ {test : M → ℝ},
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
                  test p ∂dA  := by
  intro instMetric instContinuous instContMDiff dA instFinite ds
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary
      e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
    native lap rho hM
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal, hdiff,
    hG', hcarrier, hfixed, hfixedGreen⟩ :=
    hfamily P Q R hE a ha scale g u v hu hv hG c Gc hc hpair hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  obtain ⟨n, hn⟩ :=
    RiemannianPoissonGlobalGreen.exists_global_conormal_green
      e metric C hb K.isCompact_carrier hrho f hlocal hweak
  have hfixedCutoffs :=
    RiemannianEnergyFixedBoundaryCarrierGreen.supportsFixedPoissonCutoffs_of_pairing
      e metric ⟨K.carrier, K.isCompact_carrier⟩ rho chart z0 hz hzT
        hrho f G hweak radius hfixed
  exact ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal, hdiff,
    hG', hcarrier, hfixed, hfixedGreen, hfixedCutoffs, n, hn⟩

/-- One member of a fixed-radius family after adjoining the capability to
instantiate every later nested Poisson cutoff packet. -/
structure FixedBoundaryGlobalGreenAt
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Kload : Set M) (rho : M → ℝ)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (chart : M) (z : E) (radius : ℝ)
    extends RiemannianEnergyFixedBoundaryCarrierGreen.FixedBoundaryGreenAt
      e metric Kload rho f G chart z radius where
  cutoffs : RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs
    e Kload rho chart z f G radius

/-- A finite family of load-independent radii shares one correction
representative and one global physical conormal. -/
theorem exists_regular_carrier_with_global_conormal_at_fixed_boundary_family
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
    let ds := boundaryMeasure e C metric hb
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
        (∀ i, FixedBoundaryGlobalGreenAt e metric
          (finiteBoundaryCompactRegion e C P).carrier rho f G
            (chart i) (z0 i) (radius i)) ∧
        ∃ n : Lp ℝ 2 ds, ∀ {test : M → ℝ},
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
  intro instMetric instContinuous instContMDiff dA instFinite ds
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianPoissonCorrectionRegularity.exists_regular_carrier_at_fixed_boundary_family
      e metric C hb hcomponent chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE a ha scale g u v hu hv hG c Gc hc hpair
    native lap rho hM
  obtain ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal,
      hdiff, hG', henergy, hcarrier, hfixed⟩ :=
    hfamily P Q R hE a ha scale g u v hu hv hG c Gc hc hpair hM
  let K := finiteBoundaryCompactRegion e C P
  have hrho : MemLp rho 2 (dA.restrict K.carrier) := by
    have hmeasure : native = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (m e) (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  obtain ⟨n, hn⟩ :=
    RiemannianPoissonGlobalGreen.exists_global_conormal_green
      e metric C hb K.isCompact_carrier hrho f hlocal hweak
  have hall (i) : FixedBoundaryGlobalGreenAt e metric K.carrier rho f G
      (chart i) (z0 i) (radius i) := by
    have hcutoffs :=
      RiemannianEnergyFixedBoundaryCarrierGreen.supportsFixedPoissonCutoffs_of_pairing
        e metric ⟨K.carrier, K.isCompact_carrier⟩ rho
          (chart i) (z0 i) (hz i) (hzT i) hrho f G hweak
            (radius i) (hfixed i).fixed
    exact ⟨hfixed i, hcutoffs⟩
  exact ⟨T, w, f, G, A, D, z, hT, hread, hcw, hweak, hlocal,
    hdiff, hG', henergy, hcarrier, hall, n, hn⟩


end SteklovLean.RiemannianPoissonCorrectionGlobalGreen

/-- info: 'SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal

/-- info: 'SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonCorrectionGlobalGreen.FixedBoundaryGlobalGreenAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionGlobalGreen.FixedBoundaryGlobalGreenAt

/-- info: 'SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionGlobalGreen.exists_regular_carrier_with_global_conormal_at_fixed_boundary_family
