module

public import SteklovLean.RiemannianEnergyCarrierPoisson
public import SteklovLean.RiemannianFixedZeroTracePoissonGreen

@[expose] public section

/-!
# A load-independent boundary radius for the energy Poisson carrier

This module keeps the fixed-radius carrier and the physical local Green
data on the same Poisson solution.  The boundary radius is chosen before
the compact source and its density.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen

open GenuineWeakW22 HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := FullChartAffineWeakJet.halfSpaceBasis e
abbrev m := (b e).addHaar

/-- A pre-existing compact-load energy solution receives a weak-W²,²
carrier, zero first trace, physical conormal, and sourced Poisson Green
formula on one boundary half-ball whose radius was chosen before the load. -/
theorem exists_carrier_green_of_pairing_at_fixed_boundary
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    (chart : M) (z : E) (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) chart).target) :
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
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (m e) (b e)
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (Kload : {K : Set M // IsCompact K}) (rho : M → ℝ),
        MemLp rho 2 (dA.restrict Kload.val) →
        ∀ energy : DirichletEnergyCompletion.Space (I e) dA,
          (∀ v : DirichletEnergySeminorm.Test (I e) dA,
            inner ℝ energy
              (v : DirichletEnergyCompletion.Space (I e) dA) =
                ∫ p in Kload.val, rho p *
                  DirichletEnergySeminorm.fn (I e) dA v p ∂dA) →
          Nonempty M →
          ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
              DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
                Lp ℝ 2 (dA.restrict K.val))
            (w : DirichletEnergyCompletion.Space (I e) dA)
            (f : M → ℝ)
            (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
            (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
              TangentSpace (I e) p →L[ℝ] ℝ)
            (C : WeakW22Atlas (M := M) (I e))
            (u : WeakW22Raw (I e) C),
            (∀ K (v : DirichletEnergySeminorm.Test (I e) dA),
              Tread K (v : DirichletEnergyCompletion.Space (I e) dA) =
                EnergyTestLocalL2.reading (I e) dA K.val K.property v) ∧
            (∀ K : {K : Set M // IsCompact K},
              f =ᵐ[dA.restrict K.val] (Tread K w : M → ℝ) ∧
                MemLp f 2 (dA.restrict K.val)) ∧
            energy = w ∧
            (∀ v : DirichletEnergySeminorm.Test (I e) dA,
              Integrable (fun p ↦ G p (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p)) dA ∧
              (∫ p, G p (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA) =
                  ∫ p in Kload.val, rho p *
                    DirichletEnergySeminorm.fn (I e) dA v p ∂dA) ∧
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
                  (fun _ ↦ 0) (T z') r') ∧
            WeakFirstChartSemantics.HasWeakDifferential
              (I e) (m e) (b e) f G ∧
            MemLp (fun p ↦ ‖G p‖) 2 dA ∧
            RiemannianWeakW22CarrierAssembly.IsCarrier
              (I e) (b e) (m e) f G A C u ∧
            RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
              e chart z f G radius ∧
            let T := AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)
            RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z
              (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                (I e) (b e) chart G i (T.symm x))
              (T z) radius ∧
            RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
              e chart z Kload.val rho G
              (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                (I e) (b e) chart G i (T.symm x))
              (T z) radius := by
  intro instMetric instContinuous instContDiff dA instFinite
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing_at_fixed_boundary
      e metric Aatlas hb hcomponent chart z hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro Kload rho hrho energy henergy hM
  obtain ⟨Tread, w, f, G, A, C, u, hTread, hread, henergyW,
    hphysical, hboundary, hdiff, hG, hcarrier, hfixed⟩ :=
    hfamily Kload rho hrho energy henergy hM
  obtain ⟨hH2, htrace⟩ := hfixed
  have hcenter :
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)) z = 0 := by
    simp [AffineHaarWeakTransport.affine_apply]
  have hgreen := RiemannianFixedZeroTraceConormal.exists_green_conormal
    e chart z hz hzT hcenter hradius hH2 htrace
  have hpoisson :=
    RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
      e metric Kload.val Kload.property rho hrho chart z hz hzT G hphysical
        (fun _ _ ↦ rfl) rfl hgreen
  exact ⟨Tread, w, f, G, A, C, u, hTread, hread, henergyW,
    hphysical, hboundary, hdiff, hG, hcarrier, ⟨hH2, htrace⟩,
    hgreen, hpoisson⟩

/-- The three local fixed-radius properties attached to one member of a
family, all for the same global scalar and gradient representatives. -/
structure FixedBoundaryGreenAt
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Kload : Set M) (rho : M → ℝ)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (chart : M) (z : E) (radius : ℝ) where
  fixed : RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
    e chart z f G radius
  green :
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z)
    RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z
      (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart G i (T.symm x))
      (T z) radius
  poisson :
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z)
    RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
      e chart z Kload rho G
      (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart G i (T.symm x))
      (T z) radius

/-- Finite-family version of the fixed-boundary Green construction.  All
members use one energy solution and literally the same `f,G`. -/
theorem exists_carrier_green_of_pairing_at_fixed_boundary_family
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    (chart : κ → M) (z : κ → E)
    (hz : ∀ i, z i ∈ frontier (range (I e)))
    (hzT : ∀ i, z i ∈ (extChartAt (I e) (chart i)).target) :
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
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (m e) (b e)
    ∃ radius : κ → ℝ, (∀ i, 0 < radius i) ∧
      ∀ (Kload : {K : Set M // IsCompact K}) (rho : M → ℝ),
        MemLp rho 2 (dA.restrict Kload.val) →
        ∀ energy : DirichletEnergyCompletion.Space (I e) dA,
          (∀ v : DirichletEnergySeminorm.Test (I e) dA,
            inner ℝ energy
              (v : DirichletEnergyCompletion.Space (I e) dA) =
                ∫ p in Kload.val, rho p *
                  DirichletEnergySeminorm.fn (I e) dA v p ∂dA) →
          Nonempty M →
          ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
              DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
                Lp ℝ 2 (dA.restrict K.val))
            (w : DirichletEnergyCompletion.Space (I e) dA)
            (f : M → ℝ)
            (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
            (A : ∀ p : M, TangentSpace (I e) p →L[ℝ]
              TangentSpace (I e) p →L[ℝ] ℝ)
            (C : WeakW22Atlas (M := M) (I e))
            (u : WeakW22Raw (I e) C),
            (∀ K (v : DirichletEnergySeminorm.Test (I e) dA),
              Tread K (v : DirichletEnergyCompletion.Space (I e) dA) =
                EnergyTestLocalL2.reading (I e) dA K.val K.property v) ∧
            (∀ K : {K : Set M // IsCompact K},
              f =ᵐ[dA.restrict K.val] (Tread K w : M → ℝ) ∧
                MemLp f 2 (dA.restrict K.val)) ∧
            energy = w ∧
            (∀ v : DirichletEnergySeminorm.Test (I e) dA,
              Integrable (fun p ↦ G p (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p)) dA ∧
              (∫ p, G p (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA) =
                  ∫ p in Kload.val, rho p *
                    DirichletEnergySeminorm.fn (I e) dA v p ∂dA) ∧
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
                  (fun _ ↦ 0) (T z') r') ∧
            WeakFirstChartSemantics.HasWeakDifferential
              (I e) (m e) (b e) f G ∧
            MemLp (fun p ↦ ‖G p‖) 2 dA ∧
            ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
            RiemannianWeakW22CarrierAssembly.IsCarrier
              (I e) (b e) (m e) f G A C u ∧
            ∀ i, FixedBoundaryGreenAt e metric Kload.val rho f G
              (chart i) (z i) (radius i) := by
  intro instMetric instContinuous instContDiff dA instFinite
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary_family
      e metric Aatlas hb hcomponent chart z hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro Kload rho hrho energy henergy hM
  obtain ⟨Tread, w, f, G, A, C, u, hTread, hread, _hload,
      hunique, hphysical, hboundary, hdiff, hG, henergyNorm, hcarrier, hfixed⟩ :=
    hfamily Kload rho hrho hM
  have henergyW : energy = w := hunique energy henergy
  have hlocal (i) : FixedBoundaryGreenAt e metric Kload.val rho f G
      (chart i) (z i) (radius i) := by
    obtain ⟨hH2, htrace⟩ := hfixed i
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e (z i))
    have hcenter : T (z i) = 0 := by
      simp [T, AffineHaarWeakTransport.affine_apply]
    have hgreen := RiemannianFixedZeroTraceConormal.exists_green_conormal
      e (chart i) (z i) (hz i) (hzT i) hcenter (hradius i) hH2 htrace
    have hpoisson :=
      RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
        e metric Kload.val Kload.property rho hrho (chart i) (z i)
          (hz i) (hzT i) G hphysical (fun _ _ ↦ rfl) rfl hgreen
    exact ⟨⟨hH2, htrace⟩, hgreen, hpoisson⟩
  exact ⟨Tread, w, f, G, A, C, u, hTread, hread, henergyW,
    hphysical, hboundary, hdiff, hG, henergyNorm, hcarrier, hlocal⟩

/-- A carrier already known to be regular on a fixed boundary ball can be
equipped with prescribed outer and inner cutoffs chosen before the load.
The resulting sourced Green packet records literal equality with all four
geometric choices.  This is the bridge used to keep one cutoff family while
the Poisson datum varies. -/
theorem exists_poisson_green_data_of_fixed_cutoffs
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Kload : {K : Set M // IsCompact K}) (rho : M → ℝ)
    (chart : M) (z : E) (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) chart).target) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    ∀ (hrho : MemLp rho 2 (dA.restrict Kload.val))
      (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (∀ v : DirichletEnergySeminorm.Test (I e) dA,
        Integrable (fun p ↦ G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA v) p)) dA ∧
        (∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA) =
            ∫ p in Kload.val, rho p *
              DirichletEnergySeminorm.fn (I e) dA v p ∂dA) →
      ∀ (radius : ℝ),
      RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
        e chart z f G radius →
      let T := AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)
      ∀ (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane),
        ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ Metric.ball (T z) radius → IsOpen O → T z ∈ O →
        O ⊆ Metric.ball (T z) radius → (∀ x ∈ O, χ x = 1) →
      ∀ (W : Set CoordinatePlane), IsOpen W → T z ∈ W → W ⊆ O →
        (∀ x ∈ W ∩ upperHalfPlane,
          T.symm x ∈ (extChartAt (I e) chart).target) →
      ∀ (a : CoordinatePlane → ℝ), ContDiff ℝ ∞ a →
        HasCompactSupport a → tsupport a ⊆ W →
      ∀ (U : Set CoordinatePlane), IsOpen U → T z ∈ U → U ⊆ W →
        (∀ x ∈ U, a x = 1) →
        ∃ D : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
            e chart z Kload.val rho G
              (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                (I e) (b e) chart G i (T.symm x))
              (T z) radius,
          D.χ = χ ∧ D.O = O ∧ D.a = a ∧ D.U = U := by
  intro instMetric instContinuous instContDiff dA hrho f G hphysical radius
    hfixed T χ O hχ hχc hχs hO hzO hOs hχone W hW hzW hWO hWT
    a ha hac haW U hU hzU hUW haU
  obtain ⟨hH2, htrace⟩ := hfixed
  have hcenter : T z = 0 := by
    simp [T, AffineHaarWeakTransport.affine_apply]
  have hgreen :=
    RiemannianFixedZeroTraceConormal.green_conormal_with_fixed_cutoff
      e chart z hz hzT hcenter hH2 htrace χ hχ hχc hχs O hO hzO hOs hχone
  exact
    RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal_with_fixed_cutoffs
      e metric Kload.val Kload.property rho hrho chart z hz hzT G hphysical
        (fun _ _ ↦ rfl) rfl χ O hχ hχc hχs hO hzO hOs hχone hgreen
        W hW hzW hWO hWT a ha hac haW U hU hzU hUW haU

/-- The fixed-radius correction fields support every nested cutoff packet
whose geometry fits that radius and the chosen physical chart.  Naming this
property allows the exact same fields to carry the fixed cutoffs through
later global existential packages. -/
def SupportsFixedPoissonCutoffs
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (S : Set M) (rho : M → ℝ)
    (chart : M) (z : E) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) (radius : ℝ) : Prop :=
  let T := AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e z)
  ∀ (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane),
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ Metric.ball (T z) radius → IsOpen O → T z ∈ O →
    O ⊆ Metric.ball (T z) radius → (∀ x ∈ O, χ x = 1) →
  ∀ (W : Set CoordinatePlane), IsOpen W → T z ∈ W → W ⊆ O →
    (∀ x ∈ W ∩ upperHalfPlane,
      T.symm x ∈ (extChartAt (I e) chart).target) →
  ∀ (a : CoordinatePlane → ℝ), ContDiff ℝ ∞ a →
    HasCompactSupport a → tsupport a ⊆ W →
  ∀ (U : Set CoordinatePlane), IsOpen U → T z ∈ U → U ⊆ W →
    (∀ x ∈ U, a x = 1) →
    ∃ D : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
        e chart z S rho G
          (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z) radius,
      D.χ = χ ∧ D.O = O ∧ D.a = a ∧ D.U = U

/-- The physical Poisson equation and fixed-radius carrier prove the named
fixed-cutoff capability. -/
theorem supportsFixedPoissonCutoffs_of_pairing
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (Kload : {K : Set M // IsCompact K}) (rho : M → ℝ)
    (chart : M) (z : E) (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) chart).target) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    MemLp rho 2 (dA.restrict Kload.val) →
    ∀ (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (∀ v : DirichletEnergySeminorm.Test (I e) dA,
        Integrable (fun p ↦ G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA v) p)) dA ∧
        (∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA) =
            ∫ p in Kload.val, rho p *
              DirichletEnergySeminorm.fn (I e) dA v p ∂dA) →
      ∀ radius : ℝ,
        RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
          e chart z f G radius →
        SupportsFixedPoissonCutoffs e Kload.val rho chart z f G radius := by
  intro instMetric instContinuous instContDiff dA hrho f G hphysical radius hfixed
  dsimp only [SupportsFixedPoissonCutoffs]
  exact exists_poisson_green_data_of_fixed_cutoffs
    e metric Kload rho chart z hz hzT hrho f G hphysical radius hfixed

end SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen

section AxiomCheck

/-- info: 'SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_carrier_green_of_pairing_at_fixed_boundary_family

/-- info: 'SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_poisson_green_data_of_fixed_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.exists_poisson_green_data_of_fixed_cutoffs

/-- info: 'SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs

/-- info: 'SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.supportsFixedPoissonCutoffs_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyFixedBoundaryCarrierGreen.supportsFixedPoissonCutoffs_of_pairing

end AxiomCheck
