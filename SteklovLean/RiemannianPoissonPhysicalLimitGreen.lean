module

public import SteklovLean.RiemannianPoissonFiniteInteriorTransport
public import SteklovLean.FullChartIntrinsicPoissonLimitGreen
public import SteklovLean.RiemannianPoissonConormalPairingLimit

@[expose] public section

/-! # Physical Green identity at the joint Poisson/conormal limit

The same finite plateau-Poisson family converges in intrinsic `W²,²` and in
the physical boundary conormal space.  This file identifies its finite
conormal with the canonical return map and passes the full physical Green
identity to the joint limit.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonPhysicalLimitGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet FullChartPoissonFiniteTrace
open RiemannianGlobalBoundaryMeasure
open RiemannianPoissonFirstTraceLimit
open RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonFinitePhysicalGreen
open RiemannianPoissonFiniteInteriorTransport
open RiemannianPoissonConormalPairingLimit
open FullChartIntrinsicPoissonLimitGreen
open RiemannianPoissonW12Carrier WeakW12Carrier WeakCovectorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev mu := (b e).addHaar

/-- A completed intrinsic Laplacian pairs integrably with every continuous
compactly supported physical test. -/
theorem integrable_laplacian_mul_compact
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (hE : Module.finrank ℝ E = 2)
    (C : CountableChartCover (M := M) (I e))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    {test : M → ℝ} (htest : Continuous test) (htestc : HasCompactSupport test) :
    Integrable (fun p ↦
      ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
          (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p * test p)
      (Pointwise.riemannianMeasure (I e) (mu e) (b e)) := by
  let native := MS.mu0 (M := M) (I e) (mu e) (b e)
    (fun _ : M ↦ 1) (0 + 2)
  letI : IsFiniteMeasureOnCompacts native :=
    MS.isFiniteMeasureOnCompacts_mu0 (I e) (mu e) (b e)
      (fun _ : M ↦ 1) (0 + 2) continuous_const (fun _ ↦ zero_lt_one)
  have ht : MemLp test 2 native := htest.memLp_of_hasCompactSupport htestc
  rw [← RiemannianCompatiblePhysicalLaplacian.unit_measure
    (I e) (mu e) (b e) (0 + 2)]
  exact (Lp.memLp (show Lp ℝ 2 native from
    RiemannianCompatibleWeakW22.laplacian
      (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
        (C.fullAtlas (I e)) u)).integrable_mul ht

/-- The native `L²` inner product with the canonical compact test is the
literal physical Laplacian pairing, with the conventional factor order. -/
theorem compactTest_inner_laplacian_eq_integral
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (hE : Module.finrank ℝ E = 2)
    (C : CountableChartCover (M := M) (I e))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    {test : M → ℝ} (htest : Continuous test) (htestc : HasCompactSupport test) :
    inner ℝ (compactTestToL2 e test htest htestc)
        (show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) =
      ∫ p,
        ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p * test p
        ∂Pointwise.riemannianMeasure (I e) (mu e) (b e) := by
  rw [← RiemannianCompatiblePhysicalLaplacian.unit_measure
    (I e) (mu e) (b e) (0 + 2)]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [compactTestToL2_coe_ae e test htest htestc] with p hp
  rw [hp]
  simp only [RCLike.inner_apply, conj_trivial]

/-- A finite conormal supplied by Green assembly is the value of the
canonical physical return map on the same two first traces. -/
theorem finiteConormal_eq_return
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ)
    (T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
      BoundaryL2 e C metric hboundary)
    (hT : ∀ w : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
      (T w : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        conormalFamilyReading e C P metric w)
    (n : BoundaryL2 e C metric hboundary)
    (hn : (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
      finiteConormalReading e C P Q R a ha scale g N) :
    n = T (fun i j ↦ localFirstTrace e C P Q R (ha i) scale g N i j) := by
  apply Lp.ext
  have hret := hT (fun i j ↦
    localFirstTrace e C P Q R (ha i) scale g N i j)
  filter_upwards [hn, hret] with p hnp hTp
  rw [hnp, hTp]
  rfl

/-- Fixed joint limits satisfy the physical Green identity with the limiting
`L²(ds_g)` conormal.  The finite energy, bulk, and boundary terms are all
known integrable before uniqueness of limits is invoked. -/
theorem green_of_joint_limits
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    (hE : Module.finrank ℝ E = 2) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    (v : Carrier (I e) (mu e) (b e) (fun _ : M ↦ 1) 0)
    (T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
      BoundaryL2 e C metric hboundary)
    (w : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2)
    (hu : Tendsto (familyCompletion e (mu e) C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
      atTop (𝓝 u))
    (hv : (SeparationQuotient.mk v :
      WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)
    (hn : Tendsto (fun N ↦ T (fun i j ↦
      localFirstTrace e C P Q R (ha i) scale g N i j))
      atTop (𝓝 (T w)))
    (hT : ∀ q : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
      (T q : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
        conormalFamilyReading e C P metric q),
    ∀ {test : M → ℝ} (htest : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test)
      (htestc : HasCompactSupport test),
      let ds := boundaryMeasure e C metric hboundary
      Integrable (fun p ↦ pair (I e) p ((raw (I e) (mu e) (b e) v).2 p)
        (mvfderiv (I e) test p))
        (Pointwise.riemannianMeasure (I e) (mu e) (b e)) ∧
      Integrable (fun p ↦ (T w : M → ℝ) p * test p) ds ∧
      Integrable (fun p ↦
        ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p * test p)
        (Pointwise.riemannianMeasure (I e) (mu e) (b e)) ∧
      (∫ p, pair (I e) p ((raw (I e) (mu e) (b e) v).2 p)
          (mvfderiv (I e) test p)
        ∂Pointwise.riemannianMeasure (I e) (mu e) (b e)) =
        (∫ p, (T w : M → ℝ) p * test p ∂ds) -
          ∫ p,
            ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
                (fun _ : M ↦ 1) (0 + 2)) from
              RiemannianCompatibleWeakW22.laplacian
                (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e)) u) : M → ℝ) p * test p
            ∂Pointwise.riemannianMeasure (I e) (mu e) (b e) := by
  intro instMetric instContinuous instContDiff r P Q R a ha scale g u v T w
    hu hv hn hT test htest htestc ds
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hboundary).1
  have htestLp : MemLp test 2 ds :=
    htest.continuous.memLp_of_hasCompactSupport htestc
  let testB : BoundaryL2 e C metric hboundary :=
    htestLp.toLp test
  let dA : Measure M := Pointwise.riemannianMeasure (I e) (mu e) (b e)
  have htestB : (testB : M → ℝ) =ᵐ[ds] test := by
    exact MemLp.coeFn_toLp _
  have henergy := tendsto_finitePoisson_physical_energy
    e C hE P Q R a ha scale g u v hu hv
      (htest.of_le (by norm_num)) htestc
  have hlap := tendsto_finitePoisson_physical_laplacian_pairing
    e C hE P Q R a ha scale g u hu
      (compactTestToL2 e test htest.continuous htestc)
      (compactTestToL2_coe_ae e test htest.continuous htestc)
  have hboundaryPair := localFirstTrace_pairing_tendsto
    e C P Q R metric hboundary a ha scale g T w hn testB
  have hfinite (N : ℕ) :
      (∫ p, inner ℝ
        (ContGrad.grad (I e)
          (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad (I e) test p) ∂dA) =
      (∫ p, (T (fun i j ↦ localFirstTrace e C P Q R
          (ha i) scale g N i j) : M → ℝ) p * (testB : M → ℝ) p ∂ds) -
      ∫ p, RiemannianSmoothChartFlux.laplacianField (I e)
          (finitePoissonScalar e C P Q R a ha scale g N) p * test p
        ∂MS.mu0 (I e) (mu e) (b e) (fun _ : M ↦ 1) (0 + 2) := by
    obtain ⟨n, hnread, hgreen⟩ :=
      exists_finiteConormal_physicalGreen_global
        e metric C hboundary P Q R a ha scale g N
    have hg := hgreen htest htestc
    have hnT := finiteConormal_eq_return
      e metric C hboundary P Q R a ha scale g N T hT n hnread
    have hboundaryEq :
        (∫ p, (n : M → ℝ) p * test p ∂ds) =
        ∫ p, (T (fun i j ↦ localFirstTrace e C P Q R
          (ha i) scale g N i j) : M → ℝ) p * (testB : M → ℝ) p ∂ds := by
      rw [hnT]
      apply integral_congr_ae
      filter_upwards [htestB] with p hp
      rw [hp]
    rw [RiemannianCompatiblePhysicalLaplacian.unit_measure
      (I e) (mu e) (b e) (0 + 2)]
    rw [← hboundaryEq]
    exact hg.2.2.2
  have hrhs := hboundaryPair.sub hlap
  have hsame := henergy.congr' (Eventually.of_forall hfinite)
  have hidentity := tendsto_nhds_unique hsame hrhs
  refine ⟨integrable_weak_energy_compact_test
      e v (htest.of_le (by norm_num)) htestc, ?_,
      integrable_laplacian_mul_compact e hE C u htest.continuous htestc, ?_⟩
  · exact (Lp.memLp (T w)).integrable_mul
      htestLp
  · have hboundaryLimit :
        (∫ p, (T w : M → ℝ) p * (testB : M → ℝ) p ∂ds) =
        ∫ p, (T w : M → ℝ) p * test p ∂ds := by
      apply integral_congr_ae
      filter_upwards [htestB] with p hp
      rw [hp]
    rw [hboundaryLimit] at hidentity
    rw [compactTest_inner_laplacian_eq_integral
      e hE C u htest.continuous htestc] at hidentity
    exact hidentity

/-- One choice of collar widths simultaneously produces the intrinsic
`W²,²` Poisson limit, its physical first-order representative, the limiting
boundary conormal, and the full physical Green identity. -/
theorem exists_joint_limit_physicalGreen
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2)
    {scale : ℝ} (hscale : 0 < scale) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
          (RiemannianCompatibleWeakW22.CompatibleWeakW22
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e))),
        ∃ v : Carrier (I e) (mu e) (b e) (fun _ : M ↦ 1) 0,
        ∃ T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
          BoundaryL2 e C metric hboundary,
        ∃ w : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
          Tendsto (familyCompletion e (mu e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
            atTop (𝓝 u) ∧
          (SeparationQuotient.mk v :
            WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
            RiemannianCompatibleWeakToW12.toWeak
              (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) u ∧
          Tendsto (fun N ↦ T (fun i j ↦
            localFirstTrace e C P Q R (ha i) scale g N i j))
            atTop (𝓝 (T w)) ∧
          (∀ q : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
            (T q : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
              conormalFamilyReading e C P metric q) ∧
          ∀ {test : M → ℝ} (htest : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test)
            (htestc : HasCompactSupport test),
            let ds := boundaryMeasure e C metric hboundary
            Integrable (fun p ↦ pair (I e) p
              ((raw (I e) (mu e) (b e) v).2 p) (mvfderiv (I e) test p))
              (Pointwise.riemannianMeasure (I e) (mu e) (b e)) ∧
            Integrable (fun p ↦ (T w : M → ℝ) p * test p) ds ∧
            Integrable (fun p ↦
              ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
                  (fun _ : M ↦ 1) (0 + 2)) from
                RiemannianCompatibleWeakW22.laplacian
                  (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
                    (C.fullAtlas (I e)) u) : M → ℝ) p * test p)
              (Pointwise.riemannianMeasure (I e) (mu e) (b e)) ∧
            (∫ p, pair (I e) p ((raw (I e) (mu e) (b e) v).2 p)
                (mvfderiv (I e) test p)
              ∂Pointwise.riemannianMeasure (I e) (mu e) (b e)) =
              (∫ p, (T w : M → ℝ) p * test p ∂ds) -
                ∫ p,
                  ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
                      (fun _ : M ↦ 1) (0 + 2)) from
                    RiemannianCompatibleWeakW22.laplacian
                      (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
                        (C.fullAtlas (I e)) u) : M → ℝ) p * test p
                  ∂Pointwise.riemannianMeasure (I e) (mu e) (b e) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨a, ha, H⟩ :=
    exists_joint_completion_physicalConormalLimit
      e C P Q R metric hboundary hE hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  obtain ⟨u, T, w, hu, hn, hT, _hrep⟩ := H g
  obtain ⟨v, hv⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  refine ⟨u, v, T, w, hu, hv, hn, hT, ?_⟩
  exact green_of_joint_limits
    e metric C hboundary hE P Q R a ha scale g u v T w hu hv hn hT

end SteklovLean.RiemannianPoissonPhysicalLimitGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonPhysicalLimitGreen.integrable_laplacian_mul_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonPhysicalLimitGreen.integrable_laplacian_mul_compact

/-- info: 'SteklovLean.RiemannianPoissonPhysicalLimitGreen.compactTest_inner_laplacian_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonPhysicalLimitGreen.compactTest_inner_laplacian_eq_integral

/-- info: 'SteklovLean.RiemannianPoissonPhysicalLimitGreen.finiteConormal_eq_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonPhysicalLimitGreen.finiteConormal_eq_return

/-- info: 'SteklovLean.RiemannianPoissonPhysicalLimitGreen.green_of_joint_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonPhysicalLimitGreen.green_of_joint_limits

/-- info: 'SteklovLean.RiemannianPoissonPhysicalLimitGreen.exists_joint_limit_physicalGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonPhysicalLimitGreen.exists_joint_limit_physicalGreen
