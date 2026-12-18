module

public import SteklovLean.RiemannianPoissonPhysicalLimitGreen
public import SteklovLean.RiemannianPoissonLimitGlobalGreen
public import SteklovLean.RiemannianPoissonCoreGlobalConormal
public import SteklovLean.RiemannianRobinWeakRepresentative
public import SteklovLean.RobinHarmonicLocalReading
public import SteklovLean.WeakW12UnitLocalReading

@[expose] public section

/-! # Cancellation of the Poisson and correction Green sources

The physical Green identity for the collar Poisson limit and the global Green
identity for its zero-boundary correction contain the same volume source with
the same sign after the correction source is unfolded.  This file records the
measure-theoretic cancellation needed to pass from those two identities to the
harmonic difference.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartPoissonFiniteTrace
open FullChartAffineWeakJet RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12Estimate
open FullChartBoundaryFinitePeetreAssembly
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open RiemannianPoissonFirstTraceLimit RiemannianPoissonW12BoundaryReturn
open WeakW12Carrier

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
abbrev X
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) := UniformSpace.Completion
  (RiemannianCompatibleWeakW22.CompatibleWeakW22
    (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)))

/-- The completed Poisson carrier is read by one compact intrinsic trace,
and that trace returns the prescribed physical boundary field.  Retaining
this package prevents later local Rellich constructions from choosing an
unrelated existential carrier. -/
def HasPhysicalPoissonTrace
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hE : Module.finrank ℝ E = 2) (u : X e C hE)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb) : Prop :=
  ∃ T : WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 →L[ℝ]
      RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb,
    IsCompactOperator T ∧
    RiemannianWeakW12TraceCompatibility.Reads
      e (mu e) C metric continuous_const (fun _ ↦ zero_lt_one) hb T ∧
    T (RiemannianCompatibleWeakToW12.toWeak
      (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u) = phi

/-- A physical representative of one specified harmonic Robin element,
together with its weak differential, physical `L²` conormal, first-order
bound, and source-free global Green identity. -/
def HasHarmonicGlobalConormal
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    (w : RobinEnergyCompletion.Space (I e) dA ds)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (n : Lp ℝ 2 ds) : Prop :=
  ∃ T : RobinEnergyLocalReading.Family (I e) dA ds,
    RobinEnergyLocalReading.OnTests (I e) dA ds T ∧
    RobinEnergyLocalReading.Reads (I e) dA ds T w f ∧
    WeakFirstChartSemantics.HasWeakDifferential (I e) (mu e) (b e) f G ∧
    MemLp (fun p ↦ ‖G p‖) 2 dA ∧
    ‖w‖ ^ 2 = (∫ p, ‖G p‖ ^ 2 ∂dA) +
      ∫ p, ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p) ^ 2 ∂ds ∧
    (∀ q : RobinEnergySeminorm.Test (I e) dA ds,
      inner ℝ w (q : RobinEnergyCompletion.Space (I e) dA ds) =
        inner ℝ n (RobinEnergyCompletion.boundary (I e) dA ds
          (q : RobinEnergyCompletion.Space (I e) dA ds)) +
        inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
          (RobinEnergyCompletion.boundary (I e) dA ds
            (q : RobinEnergyCompletion.Space (I e) dA ds))) ∧
    ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * test p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) test p) ∂dA) =
        ∫ p, (n : M → ℝ) p * test p ∂ds

/-- The physical covector energy of the retained representative is bounded
by the norm of the same Robin-energy element. -/
theorem HasHarmonicGlobalConormal.gradient_energy_le
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {w : RobinEnergyCompletion.Space (I e) dA ds}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 ds} (h : HasHarmonicGlobalConormal e dA ds w f G n) :
    (∫ p, ‖G p‖ ^ 2 ∂dA) ≤ ‖w‖ ^ 2 := by
  obtain ⟨_T, _hT, _hread, _hdiff, _hG, henergy, _hpair, _hgreen⟩ := h
  have hb : 0 ≤ ∫ p,
      ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p) ^ 2 ∂ds :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith only [henergy, hb]

/-- The harmonic Robin energy is exactly the conormal pairing with its
boundary value plus the boundary square norm.  The Green identity is given
on the dense smooth test core; Riesz uniqueness promotes it to the completed
energy space before the vector itself is used as a test. -/
theorem HasHarmonicGlobalConormal.norm_sq_eq_conormal_boundary
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {w : RobinEnergyCompletion.Space (I e) dA ds}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 ds} (h : HasHarmonicGlobalConormal e dA ds w f G n) :
    ‖w‖ ^ 2 =
      inner ℝ n (RobinEnergyCompletion.boundary (I e) dA ds w) +
        ‖RobinEnergyCompletion.boundary (I e) dA ds w‖ ^ 2 := by
  obtain ⟨_T, _hT, _hread, _hdiff, _hG, _henergy, hpair, _hgreen⟩ := h
  let phi := RobinEnergyCompletion.boundary (I e) dA ds w
  have hw : w = RobinBoundaryResponse.solution (I e) dA ds (n + phi) := by
    apply (RobinEnergyCompletion.dense_tests (I e) dA ds).eq_of_inner_left ℝ
    intro q
    rw [RobinBoundaryResponse.inner_solution, inner_add_left]
    exact hpair q
  calc
    ‖w‖ ^ 2 = inner ℝ w w := (real_inner_self_eq_norm_sq w).symm
    _ = inner ℝ (n + phi) phi := by
      have hboundary := congrArg
        (RobinEnergyCompletion.boundary (I e) dA ds) hw
      rw [hw, RobinBoundaryResponse.inner_solution]
      exact congrArg (inner ℝ (n + phi)) hboundary.symm
    _ = inner ℝ n phi + ‖phi‖ ^ 2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]

/-- Cauchy--Schwarz turns the exact harmonic energy identity into the form
used to absorb the compact interior remainder in the global Rellich bound. -/
theorem HasHarmonicGlobalConormal.norm_sq_le_conormal_boundary
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {w : RobinEnergyCompletion.Space (I e) dA ds}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 ds} (h : HasHarmonicGlobalConormal e dA ds w f G n) :
    ‖w‖ ^ 2 ≤ ‖n‖ *
      ‖RobinEnergyCompletion.boundary (I e) dA ds w‖ +
        ‖RobinEnergyCompletion.boundary (I e) dA ds w‖ ^ 2 := by
  rw [h.norm_sq_eq_conormal_boundary e dA ds]
  exact add_le_add
    (real_inner_le_norm n
      (RobinEnergyCompletion.boundary (I e) dA ds w)) le_rfl

/-- Every compact scalar mass of the retained representative is controlled
by the same Robin-energy norm.  The displayed constant is the norm of the
fixed compact reading carried by the global-conormal package. -/
theorem HasHarmonicGlobalConormal.exists_compact_scalar_mass_le
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (dA ds : Measure M) [IsFiniteMeasureOnCompacts dA] [IsFiniteMeasure ds]
    {w : RobinEnergyCompletion.Space (I e) dA ds}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 ds} (h : HasHarmonicGlobalConormal e dA ds w f G n)
    (K : {K : Set M // IsCompact K}) :
    ∃ B : ℝ, 0 ≤ B ∧ (∫ p in K.val, f p ^ 2 ∂dA) ≤ B * ‖w‖ ^ 2 := by
  obtain ⟨T, _hT, hread, _hdiff, _hG, _henergy, _hpair, _hgreen⟩ := h
  exact ⟨‖T K‖ ^ 2, sq_nonneg _,
    RobinEnergyLocalReading.integral_sq_le (I e) dA ds T w f hread K⟩

/-- The retained first-order representative of a completed Poisson element
satisfies its physical compact-source equation on the original smooth
zero-boundary core.  This is the exact input needed to recover a sourced
coordinate divergence formula for any local Green packet built from that
same completed element. -/
def HasPoissonInteriorEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    (dA : Measure M) (S : Set M) (rho : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) : Prop :=
  ∀ q : DirichletEnergySeminorm.Test (I e) dA,
    Integrable (fun p ↦ G p (ContGrad.grad (I e)
      (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
    (∫ p, G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
      ∫ p in S, rho p * DirichletEnergySeminorm.fn (I e) dA q p ∂dA

/-- The concrete Poisson/correction decomposition tied to one specified
completed Poisson carrier. -/
def IsBoundaryGreenCarrier
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2)
    (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) : Prop :=
  ∃ (vp : WeakW12Carrier.Carrier
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
    (SeparationQuotient.mk vp :
        WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u ∧
    f = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).1 - fc ∧
    G = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 - Gc ∧
    HasPoissonInteriorEquation e
      (Pointwise.riemannianMeasure (I e) (mu e) (b e)) S
      (fun p ↦ -((show Lp ℝ 2
          (MS.mu0 (M := M) (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p)
      (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 ∧
    RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
      e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (mu e) (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p)
        fc Gc

/-- The concrete Poisson/correction decomposition tied to one completed
carrier and one prescribed boundary radius.  The exact-radius correction
packet uses the same scalar and gradient fields as the harmonic difference. -/
def IsBoundaryGreenCarrierAtRadius
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2)
    (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) (chart : M) (z0 : E) (radius : ℝ) : Prop :=
  ∃ (vp : WeakW12Carrier.Carrier
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
    (SeparationQuotient.mk vp :
        WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u ∧
    f = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).1 - fc ∧
    G = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 - Gc ∧
    HasPoissonInteriorEquation e
      (Pointwise.riemannianMeasure (I e) (mu e) (b e)) S
      (fun p ↦ -((show Lp ℝ 2
          (MS.mu0 (M := M) (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p)
      (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 ∧
    RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
      e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (mu e) (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p)
        fc Gc ∧
    0 < radius ∧
    RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
      e chart z0 fc Gc radius ∧
    (let T := AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z0);
      RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
          (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart Gc i (T.symm x))
          (T z0) radius ∧
        RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
          e chart z0 S
          (fun p ↦ -((show Lp ℝ 2
              (MS.mu0 (M := M) (I e) (mu e) (b e)
                (fun _ : M ↦ 1) (0 + 2)) from
            RiemannianCompatibleWeakW22.laplacian
              (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) u) : M → ℝ) p)
          Gc
          (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart Gc i (T.symm x))
          (T z0) radius) ∧
    RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs
      e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (mu e) (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p)
        chart z0 fc Gc radius


/-- Forgetting the prescribed radius recovers the ordinary identified Poisson
carrier without changing any witness. -/
theorem IsBoundaryGreenCarrierAtRadius.to_isBoundaryGreenCarrier
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {u : X e C hE} {chart : M} {z0 : E} {radius : ℝ}
    (h : IsBoundaryGreenCarrierAtRadius
      e C hE S f G u chart z0 radius) :
    IsBoundaryGreenCarrier e C hE S f G u := by
  rcases h with ⟨vp, fc, Gc, hvp, hf, hG, hPoisson, hlocal,
    _hradius, _hfixed, _hfixedGreen, _hfixedCutoffs⟩
  exact ⟨vp, fc, Gc, hvp, hf, hG, hPoisson, hlocal⟩

/-- The concrete Poisson/correction decomposition behind a harmonic Green
representative.  It retains an identified intrinsic completed carrier and
the boundary-local Green packets of the correction. -/
def HasBoundaryGreenDecomposition
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) : Prop :=
  ∃ u : X e C hE, IsBoundaryGreenCarrier e C hE S f G u

/-- Subtracting two Green identities removes a volume term when the second
source is almost everywhere the negative of the first.  All integrability
needed by `integral_sub` and `integral_neg` is retained explicitly. -/
theorem subtract_green_of_neg_source
    (dA ds : Measure M)
    {poissonEnergy correctionEnergy poissonBoundary correctionBoundary
      lapSource correctionSource : M → ℝ}
    (hpe : Integrable poissonEnergy dA)
    (hce : Integrable correctionEnergy dA)
    (hpb : Integrable poissonBoundary ds)
    (hcb : Integrable correctionBoundary ds)
    (_hlap : Integrable lapSource dA)
    (_hcorr : Integrable correctionSource dA)
    (hsource : correctionSource =ᵐ[dA] fun p ↦ -lapSource p)
    (hpoisson : (∫ p, poissonEnergy p ∂dA) =
      (∫ p, poissonBoundary p ∂ds) - ∫ p, lapSource p ∂dA)
    (hcorrection : (∫ p, correctionEnergy p ∂dA) =
      (∫ p, correctionBoundary p ∂ds) +
        ∫ p, correctionSource p ∂dA) :
    Integrable (fun p ↦ poissonEnergy p - correctionEnergy p) dA ∧
    Integrable (fun p ↦ poissonBoundary p - correctionBoundary p) ds ∧
    (∫ p, poissonEnergy p - correctionEnergy p ∂dA) =
      ∫ p, poissonBoundary p - correctionBoundary p ∂ds := by
  refine ⟨hpe.sub hce, hpb.sub hcb, ?_⟩
  rw [integral_sub hpe hce, integral_sub hpb hcb, hpoisson, hcorrection]
  have hs : (∫ p, correctionSource p ∂dA) = -∫ p, lapSource p ∂dA := by
    rw [integral_congr_ae hsource, integral_neg]
  rw [hs]
  ring

/-- The boundary difference in the preceding cancellation is represented by
the actual `L²` class `nP - nC`. -/
theorem subtract_green_conormal
    (dA ds : Measure M) (nP nC : Lp ℝ 2 ds)
    {poissonEnergy correctionEnergy lapSource correctionSource : M → ℝ}
    {test : M → ℝ} (htest : MemLp test 2 ds)
    (hpe : Integrable poissonEnergy dA)
    (hce : Integrable correctionEnergy dA)
    (hlap : Integrable lapSource dA)
    (hcorr : Integrable correctionSource dA)
    (hsource : correctionSource =ᵐ[dA] fun p ↦ -lapSource p)
    (hpoisson : (∫ p, poissonEnergy p ∂dA) =
      (∫ p, (nP : M → ℝ) p * test p ∂ds) -
        ∫ p, lapSource p ∂dA)
    (hcorrection : (∫ p, correctionEnergy p ∂dA) =
      (∫ p, (nC : M → ℝ) p * test p ∂ds) +
        ∫ p, correctionSource p ∂dA) :
    let nH := nP - nC
    Integrable (fun p ↦ poissonEnergy p - correctionEnergy p) dA ∧
    Integrable (fun p ↦ (nH : M → ℝ) p * test p) ds ∧
    (∫ p, poissonEnergy p - correctionEnergy p ∂dA) =
      ∫ p, (nH : M → ℝ) p * test p ∂ds := by
  dsimp only
  have hp : Integrable (fun p ↦ (nP : M → ℝ) p * test p) ds :=
    (Lp.memLp nP).integrable_mul htest
  have hc : Integrable (fun p ↦ (nC : M → ℝ) p * test p) ds :=
    (Lp.memLp nC).integrable_mul htest
  have hsub := subtract_green_of_neg_source dA ds hpe hce hp hc
    hlap hcorr hsource hpoisson hcorrection
  have hae : (fun p ↦ ((nP - nC : Lp ℝ 2 ds) : M → ℝ) p * test p) =ᵐ[ds]
      fun p ↦ (nP : M → ℝ) p * test p - (nC : M → ℝ) p * test p := by
    filter_upwards [Lp.coeFn_sub nP nC] with p hp
    rw [hp]
    change ((nP : M → ℝ) p - (nC : M → ℝ) p) * test p = _
    ring
  refine ⟨hsub.1, hsub.2.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  exact hsub.2.2

/-- For the actual same-collar Poisson limit, the compactly supported source
used by the correction Green theorem is the negative of the literal physical
Laplacian pairing. -/
theorem correctionSource_mul_ae_eq_neg_laplacian_mul
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e (mu e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale g)
      atTop (𝓝 u)) (test : M → ℝ) :
    let native := MS.mu0 (M := M) (I e) (mu e) (b e)
      (fun _ : M ↦ 1) (0 + 2)
    let lap := RiemannianCompatibleWeakW22.laplacian
      (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
        (C.fullAtlas (I e)) u
    let rho : M → ℝ := fun p ↦
      -((show Lp ℝ 2 native from lap) : M → ℝ) p
    (fun p ↦
      ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p * test p) =ᵐ[
        Pointwise.riemannianMeasure (I e) (mu e) (b e)]
      fun p ↦ -(((show Lp ℝ 2 native from lap) : M → ℝ) p * test p) := by
  dsimp only
  rw [← RiemannianCompatiblePhysicalLaplacian.unit_measure
    (I e) (mu e) (b e) (0 + 2)]
  have hlap :=
    RiemannianPoissonLaplacianCompactSupport.limit_laplacian_eq_indicator
      e (mu e) C P Q R hE a ha scale g u hu
  filter_upwards [hlap] with p hp
  by_cases hpK : p ∈ (finiteBoundaryCompactRegion e C P).carrier
  · simp only [Set.indicator_of_mem hpK]
    ring
  · have hz :
        ((show Lp ℝ 2 (MS.mu0 (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p = 0 := by
      simpa only [Set.indicator_of_notMem hpK] using hp
    simp only [Set.indicator_of_notMem hpK, hz, zero_mul, neg_zero]

set_option maxHeartbeats 10000000 in
/-- Every physical `H³⁄²` boundary datum has a harmonic Robin lift with an
actual compact-local scalar representative.  Its physical weak differential
carries an `L²` conormal and satisfies the source-free global Green identity.
The Poisson field, correction, and representative are tied to the same collar
family and the same abstract harmonic element. -/
theorem exists_harmonic_lift_global_green_with_physical_trace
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
      ∃ u : X e C hE,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        HasHarmonicGlobalConormal e dA ds w f G n ∧
        HasBoundaryGreenDecomposition e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G ∧
        IsBoundaryGreenCarrier e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G u ∧
        HasPhysicalPoissonTrace e metric C hb hE u
          (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A v
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  letI : IsFiniteMeasureOnCompacts ds := inferInstance
  letI : InnerProductSpace ℝ
      (RobinEnergyCompletion.Space (I e) dA ds) :=
    RobinEnergyCompletion.instInnerProductSpace (I e) dA ds
  obtain ⟨a, ha, hall⟩ :=
    RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals
      e metric C hb hcomponent hM P Q R hE scale A
  obtain ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, hc⟩ := hall v
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨vp, hvp⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk vp :
    WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvp
  let native := MS.mu0 (M := M) (I e) (mu e) (b e)
    (fun _ : M ↦ 1) (0 + 2)
  let lap := RiemannianCompatibleWeakW22.laplacian
    (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
      (C.fullAtlas (I e)) u
  let rho : M → ℝ := fun p ↦
    -((show Lp ℝ 2 native from lap) : M → ℝ) p
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho _ w₀ at hc
  obtain ⟨Tc, wc, fc, Gc, Ac, D, z, nc, hTc, hreadc, hcw, hpair,
    hdiff, hGc, hcarrier, hlocalGreenC, hgreenC⟩ := hc
  obtain ⟨Tr, hTr, hrep⟩ :=
    RiemannianRobinWeakRepresentative.exists_representative
      e metric C hb hcomponent
  let fP : M → ℝ := (raw (I e) (mu e) (b e) vp).1
  let GP : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ :=
    (raw (I e) (mu e) (b e) vp).2
  let fH := fP - fc
  let GH := GP - Gc
  let nH := T q - nc
  have hdiffP : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fP GP :=
    (WeakW12Carrier.data (I e) (mu e) (b e) vp).weak
  have hdiffH : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fH GH := by
    exact hdiffP.sub (I e) (mu e) (b e) hdiff
  have hGP : MemLp (fun p ↦ ‖GP p‖) 2 dA := by
    have h := (WeakW12Carrier.data
      (I e) (mu e) (b e) vp).gradient_mem
    have hunit : MS.mu1 (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 = dA := by
      change (Pointwise.riemannianMeasure (M := M)
        (I e) (mu e) (b e)).withDensity
          (Pointwise.wt (fun _ : M ↦ 1) (2 * 0 + 2)) = dA
      rw [Pointwise.wt_one]
      exact withDensity_one
    rw [hunit] at h
    simpa only [GP, dA] using h
  have hGH : MemLp (fun p ↦ ‖GH p‖) 2 dA := by
    have hm : AEStronglyMeasurable (fun p ↦ ‖GH p‖) dA := by
      simpa only [withDensity_one, dA] using
        (hdiffH.norm_measurable (I e) (mu e) (b e) 1)
    apply (hGP.add hGc).of_le
      hm
    filter_upwards [] with p
    calc
      ‖‖GP p - Gc p‖‖ = ‖GP p - Gc p‖ :=
        Real.norm_of_nonneg (norm_nonneg
          (show TangentSpace (I e) p →L[ℝ] ℝ from GP p - Gc p))
      _ ≤ ‖GP p‖ + ‖Gc p‖ := by
        exact norm_sub_le (GP p)
          (show TangentSpace (I e) p →L[ℝ] ℝ from Gc p)
      _ = ‖‖GP p‖ + ‖Gc p‖‖ := by
        rw [Real.norm_of_nonneg
          (add_nonneg (norm_nonneg (GP p)) (norm_nonneg (Gc p)))]
  have hv' : Tendsto
      (familySum e (mu e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk vp)) := by
    simpa only [hvp] using hv
  have hreadP : RobinEnergyLocalReading.Reads (I e) dA ds Tr w₀ fP := by
    intro K
    let SR : WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val) :=
      SeparationQuotient.liftCLM
        (WeakW12UnitLocalReading.restriction (I e) (mu e) (b e) K.val)
        (fun _ _ h ↦
          (h.map (WeakW12UnitLocalReading.restriction
            (I e) (mu e) (b e) K.val).continuous).eq)
    have hleft : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (Tr K w₀)) :=
      (Tr K).continuous.continuousAt.tendsto.comp hw
    have hright : Tendsto (fun N ↦ SR
        (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      SR.continuous.continuousAt.tendsto.comp hv'
    have hseq (N : ℕ) : Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds) =
        SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) := by
      apply Lp.ext
      have hL : ((Tr K
          (familyTest e C P Q R dA ds a ha scale g N :
            RobinEnergyCompletion.Space (I e) dA ds)) : M → ℝ) =ᵐ[
            dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        rw [hTr K]
        exact RobinEnergyTestLocalL2.reading_ae
          (I e) dA ds K.val K.property
            (familyTest e C P Q R dA ds a ha scale g N)
      have hV : ((SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) :
            Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        simpa only [SR, familySum, SeparationQuotient.liftCLM_mk,
          RiemannianPoissonW12BoundaryReturn.raw_familySumWeak_fn]
          using WeakW12UnitLocalReading.restriction_ae
            (I e) (mu e) (b e) K.val
              (familySumWeak e (mu e) C P Q R continuous_const
                (fun _ ↦ zero_lt_one) a ha scale g N)
      exact hL.trans hV.symm
    have hright' : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      hright.congr' (Eventually.of_forall fun N ↦ (hseq N).symm)
    have hlim : Tr K w₀ = SR (SeparationQuotient.mk vp) :=
      tendsto_nhds_unique hleft hright'
    have hVlim : ((SR (SeparationQuotient.mk vp) :
        Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val] fP := by
      simpa only [SR, SeparationQuotient.liftCLM_mk, fP] using
        WeakW12UnitLocalReading.restriction_ae
          (I e) (mu e) (b e) K.val vp
    rw [hlim]
    exact hVlim.symm
  have hreadH : RobinEnergyLocalReading.Reads (I e) dA ds Tr w fH := by
    intro K
    simpa only [fH, hwdef] using
      (RobinHarmonicLocalReading.reading (I e) (mu e) (b e) ds
      (by
        change ∀ᵐ p ∂boundaryMeasure e C metric hb,
          p ∈ (I e).boundary M
        rw [← (boundaryMeasure_spec e C metric hb).2.1]
        exact ae_restrict_mem hb.measurableSet)
      K.property (Tr K) (hTr K) (Tc K) (hTc K) w₀ wc hcw fP fc
      (hreadP K).symm (hreadc K).1).symm
  have hgreenH : ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ GH p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (nH : M → ℝ) p * test p) ds ∧
      (∫ p, GH p (ContGrad.grad (I e) test p) ∂dA) =
        ∫ p, (nH : M → ℝ) p * test p ∂ds := by
    intro test htest htestc
    have htestLp : MemLp test 2 ds :=
      htest.continuous.memLp_of_hasCompactSupport htestc
    obtain ⟨hpe, hpb, hlap, hP⟩ :=
      RiemannianPoissonPhysicalLimitGreen.green_of_joint_limits
        e metric C hb hE P Q R a ha scale g u vp T q hu hvp hn hT
          htest htestc
    obtain ⟨hce, hcorr, hcb, hC⟩ := hgreenC htest htestc
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu test
    have hsub := subtract_green_conormal dA ds (T q) nc htestLp
      hpe hce hlap hcorr hsource hP hC
    simpa only [fP, GP, fH, GH, nH, WeakCovectorPairing.pair_mvfderiv,
      Pi.sub_apply, sub_apply] using hsub
  obtain ⟨fr, Gr, _ur, _hur, _hdr, _hconvr, _hhaar, _hscalar, _hfr,
    _hGr, _henergy, hreadr, hpairr, hweakr⟩ := hrep w
  have hsame : fH =ᵐ[dA] fr := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (by fun_prop)
    let : LocallyCompactSpace (EuclideanHalfSpace 2) := hclosed.locallyCompactSpace
    let : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
    have hx := (ae_eq_restrict_iUnion_iff (μ := dA) (compactCovering M)
      fH fr).2 (fun k ↦ (hreadH
        ⟨compactCovering M k, isCompact_compactCovering M k⟩).trans
          (hreadr ⟨compactCovering M k, isCompact_compactCovering M k⟩).1.symm)
    simpa only [iUnion_compactCovering, Measure.restrict_univ] using hx
  have hgrad : ∀ᵐ p ∂dA, GH p = Gr p := by
    have hx : fH =ᵐ[(Pointwise.riemannianMeasure (I e) (mu e) (b e)).withDensity
        (Pointwise.wt (fun _ : M ↦ 1) 0)] fr := by
      rw [Pointwise.wt_one]
      change fH =ᵐ[dA.withDensity (1 : M → ENNReal)] fr
      rw [withDensity_one]
      exact hsame
    have hy := hdiffH.gradient_unique (I e) (mu e) (b e) hweakr
      measurable_const (fun _ ↦ zero_lt_one) 0 hx 1
    change ∀ᵐ p ∂dA.withDensity (1 : M → ENNReal), GH p = Gr p at hy
    rw [withDensity_one] at hy
    exact hy
  have hpairH (test : RobinEnergySeminorm.Test (I e) dA ds) :
      inner ℝ w (test : RobinEnergyCompletion.Space (I e) dA ds) =
        inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) +
        inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
          (RobinEnergyCompletion.boundary (I e) dA ds
            (test : RobinEnergyCompletion.Space (I e) dA ds)) := by
    have hp := hpairr test
    have hg := hgreenH (RobinEnergySeminorm.regular (I e) dA ds test)
      (RobinEnergySeminorm.compact (I e) dA ds test)
    have heval : (fun p ↦ Gr p (ContGrad.grad (I e)
        (RobinEnergySeminorm.fn (I e) dA ds test) p)) =ᵐ[dA]
        fun p ↦ GH p (ContGrad.grad (I e)
          (RobinEnergySeminorm.fn (I e) dA ds test) p) :=
      hgrad.mono fun p hp ↦ congrArg
        (fun z : TangentSpace (I e) p →L[ℝ] ℝ ↦ z
          (ContGrad.grad (I e) (RobinEnergySeminorm.fn (I e) dA ds test) p)) hp.symm
    have hninner : inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
        (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (nH : M → ℝ) p * RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    have hbinner : inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
        (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
          RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    calc
      _ = (∫ p, Gr p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := hp.2
      _ = (∫ p, GH p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [integral_congr_ae heval]
      _ = (∫ p, (nH : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [hg.2.2]
      _ = _ := by rw [← hninner, ← hbinner]
  have henergyH : ‖w‖ ^ 2 = (∫ p, ‖GH p‖ ^ 2 ∂dA) +
      ∫ p, ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p) ^ 2 ∂ds := by
    rw [_henergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with p hp
    rw [hp]
  have hPoissonInterior : HasPoissonInteriorEquation e dA
      (finiteBoundaryCompactRegion e C P).carrier rho GP := by
    intro test
    let testFn := DirichletEnergySeminorm.fn (I e) dA test
    have hgreen :=
      FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_canonical_global
        e C hE P Q R a ha scale g u vp hu hvp
        ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
        (DirichletEnergySeminorm.compact (I e) dA test)
        (fun p hp ↦
          (show ↥(DirichletEnergyTests.tests (M := M) (I e)) from test).property.2.2 p hp)
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu testFn
    have hlapPair :=
      RiemannianPoissonPhysicalLimitGreen.compactTest_inner_laplacian_eq_integral
        e hE C u
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)
    let lapFn : M → ℝ :=
      ((show Lp ℝ 2 native from lap) : M → ℝ)
    change inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
      ∫ p, lapFn p * testFn p ∂dA at hlapPair
    have hinner : -inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
        ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
          rho p * testFn p ∂dA := by
      calc
        -inner ℝ
            (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
              (DirichletEnergySeminorm.regular (I e) dA test).continuous
              (DirichletEnergySeminorm.compact (I e) dA test)) lap =
            -(∫ p, lapFn p * testFn p ∂dA) := by
              rw [hlapPair]
        _ = ∫ p, -(lapFn p * testFn p) ∂dA := by
              rw [integral_neg]
        _ = ∫ p,
            (((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
              testFn p) ∂dA := integral_congr_ae hsource.symm
        _ = ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
            rho p * testFn p ∂dA := by
              have hind : (fun p ↦
                  ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
                    testFn p) =
                  (finiteBoundaryCompactRegion e C P).carrier.indicator
                    (fun p ↦ rho p * testFn p) := by
                funext p
                by_cases hp : p ∈ (finiteBoundaryCompactRegion e C P).carrier <;>
                  simp [hp]
              rw [hind]
              exact integral_indicator
                (finiteBoundaryCompactRegion e C P).isCompact_carrier.measurableSet
    refine ⟨?_, ?_⟩
    · simpa only [GP, WeakCovectorPairing.pair_mvfderiv] using
        FullChartIntrinsicPoissonLimitGreen.integrable_weak_energy_compact_test
          e vp ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
            (DirichletEnergySeminorm.compact (I e) dA test)
    · simpa only [GP, testFn, WeakCovectorPairing.pair_mvfderiv] using
        hgreen.trans hinner
  have hcarrier : IsBoundaryGreenCarrier e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH u :=
    ⟨vp, fc, Gc, hvp, rfl, rfl, hPoissonInterior, hlocalGreenC⟩
  have hdecomp : HasBoundaryGreenDecomposition e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH := ⟨u, hcarrier⟩
  refine ⟨w₀, w, fH, GH, nH, u, hwdef, hboundary, hcorrection,
    ⟨Tr, hTr, hreadH, hdiffH, hGH, henergyH, hpairH, hgreenH⟩,
      hdecomp, hcarrier, ?_⟩
  obtain ⟨Tb, ⟨hcompact, hreads⟩, _hunique⟩ :=
    RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace
      e (mu e) C metric continuous_const (fun _ ↦ zero_lt_one) hb (δ := 0)
  refine ⟨Tb, hcompact, hreads, ?_⟩
  exact RiemannianPoissonW12BoundaryReturn.trace_limit_eq_physical_of_reads
    e (mu e) C metric hb P Q R continuous_const (fun _ ↦ zero_lt_one)
      A Tb hreads a ha v
        (RiemannianCompatibleWeakToW12.toWeak
          (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u) hv


set_option maxHeartbeats 10000000 in
/-- At a fixed boundary chart point, every physical `H³⁄²` datum has a
harmonic Robin lift whose identified Poisson carrier retains the correction
on one radius chosen before the plateau and datum, together with the global
source-free Green identity and physical trace. -/
theorem exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ radius : ℝ, 0 < radius ∧
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
      ∃ u : X e C hE,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        HasHarmonicGlobalConormal e dA ds w f G n ∧
        HasBoundaryGreenDecomposition e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G ∧
        IsBoundaryGreenCarrier e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G u ∧
        IsBoundaryGreenCarrierAtRadius e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G u
          chart z0 radius ∧
        HasPhysicalPoissonTrace e metric C hb hE u
          (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  letI : IsFiniteMeasureOnCompacts ds := inferInstance
  letI : InnerProductSpace ℝ
      (RobinEnergyCompletion.Space (I e) dA ds) :=
    RobinEnergyCompletion.instInnerProductSpace (I e) dA ds
  obtain ⟨radius, hradius, hcore⟩ :=
    RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A v
  obtain ⟨a, ha, hall⟩ := hcore P Q R hE scale A
  obtain ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, hc⟩ := hall v
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨vp, hvp⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk vp :
    WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvp
  let native := MS.mu0 (M := M) (I e) (mu e) (b e)
    (fun _ : M ↦ 1) (0 + 2)
  let lap := RiemannianCompatibleWeakW22.laplacian
    (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
      (C.fullAtlas (I e)) u
  let rho : M → ℝ := fun p ↦
    -((show Lp ℝ 2 native from lap) : M → ℝ) p
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
      chart z0 radius _ w₀ at hc
  obtain ⟨Tc, wc, fc, Gc, Ac, D, z, nc, hTc, hreadc, hcw, hpair,
    hdiff, hGc, hcarrier, hlocalGreenC, hfixedC, hfixedGreenC,
    hfixedCutoffsC, hgreenC⟩ := hc
  obtain ⟨Tr, hTr, hrep⟩ :=
    RiemannianRobinWeakRepresentative.exists_representative
      e metric C hb hcomponent
  let fP : M → ℝ := (raw (I e) (mu e) (b e) vp).1
  let GP : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ :=
    (raw (I e) (mu e) (b e) vp).2
  let fH := fP - fc
  let GH := GP - Gc
  let nH := T q - nc
  have hdiffP : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fP GP :=
    (WeakW12Carrier.data (I e) (mu e) (b e) vp).weak
  have hdiffH : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fH GH := by
    exact hdiffP.sub (I e) (mu e) (b e) hdiff
  have hGP : MemLp (fun p ↦ ‖GP p‖) 2 dA := by
    have h := (WeakW12Carrier.data
      (I e) (mu e) (b e) vp).gradient_mem
    have hunit : MS.mu1 (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 = dA := by
      change (Pointwise.riemannianMeasure (M := M)
        (I e) (mu e) (b e)).withDensity
          (Pointwise.wt (fun _ : M ↦ 1) (2 * 0 + 2)) = dA
      rw [Pointwise.wt_one]
      exact withDensity_one
    rw [hunit] at h
    simpa only [GP, dA] using h
  have hGH : MemLp (fun p ↦ ‖GH p‖) 2 dA := by
    have hm : AEStronglyMeasurable (fun p ↦ ‖GH p‖) dA := by
      simpa only [withDensity_one, dA] using
        (hdiffH.norm_measurable (I e) (mu e) (b e) 1)
    apply (hGP.add hGc).of_le
      hm
    filter_upwards [] with p
    calc
      ‖‖GP p - Gc p‖‖ = ‖GP p - Gc p‖ :=
        Real.norm_of_nonneg (norm_nonneg
          (show TangentSpace (I e) p →L[ℝ] ℝ from GP p - Gc p))
      _ ≤ ‖GP p‖ + ‖Gc p‖ := by
        exact norm_sub_le (GP p)
          (show TangentSpace (I e) p →L[ℝ] ℝ from Gc p)
      _ = ‖‖GP p‖ + ‖Gc p‖‖ := by
        rw [Real.norm_of_nonneg
          (add_nonneg (norm_nonneg (GP p)) (norm_nonneg (Gc p)))]
  have hv' : Tendsto
      (familySum e (mu e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk vp)) := by
    simpa only [hvp] using hv
  have hreadP : RobinEnergyLocalReading.Reads (I e) dA ds Tr w₀ fP := by
    intro K
    let SR : WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val) :=
      SeparationQuotient.liftCLM
        (WeakW12UnitLocalReading.restriction (I e) (mu e) (b e) K.val)
        (fun _ _ h ↦
          (h.map (WeakW12UnitLocalReading.restriction
            (I e) (mu e) (b e) K.val).continuous).eq)
    have hleft : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (Tr K w₀)) :=
      (Tr K).continuous.continuousAt.tendsto.comp hw
    have hright : Tendsto (fun N ↦ SR
        (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      SR.continuous.continuousAt.tendsto.comp hv'
    have hseq (N : ℕ) : Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds) =
        SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) := by
      apply Lp.ext
      have hL : ((Tr K
          (familyTest e C P Q R dA ds a ha scale g N :
            RobinEnergyCompletion.Space (I e) dA ds)) : M → ℝ) =ᵐ[
            dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        rw [hTr K]
        exact RobinEnergyTestLocalL2.reading_ae
          (I e) dA ds K.val K.property
            (familyTest e C P Q R dA ds a ha scale g N)
      have hV : ((SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) :
            Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        simpa only [SR, familySum, SeparationQuotient.liftCLM_mk,
          RiemannianPoissonW12BoundaryReturn.raw_familySumWeak_fn]
          using WeakW12UnitLocalReading.restriction_ae
            (I e) (mu e) (b e) K.val
              (familySumWeak e (mu e) C P Q R continuous_const
                (fun _ ↦ zero_lt_one) a ha scale g N)
      exact hL.trans hV.symm
    have hright' : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      hright.congr' (Eventually.of_forall fun N ↦ (hseq N).symm)
    have hlim : Tr K w₀ = SR (SeparationQuotient.mk vp) :=
      tendsto_nhds_unique hleft hright'
    have hVlim : ((SR (SeparationQuotient.mk vp) :
        Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val] fP := by
      simpa only [SR, SeparationQuotient.liftCLM_mk, fP] using
        WeakW12UnitLocalReading.restriction_ae
          (I e) (mu e) (b e) K.val vp
    rw [hlim]
    exact hVlim.symm
  have hreadH : RobinEnergyLocalReading.Reads (I e) dA ds Tr w fH := by
    intro K
    simpa only [fH, hwdef] using
      (RobinHarmonicLocalReading.reading (I e) (mu e) (b e) ds
      (by
        change ∀ᵐ p ∂boundaryMeasure e C metric hb,
          p ∈ (I e).boundary M
        rw [← (boundaryMeasure_spec e C metric hb).2.1]
        exact ae_restrict_mem hb.measurableSet)
      K.property (Tr K) (hTr K) (Tc K) (hTc K) w₀ wc hcw fP fc
      (hreadP K).symm (hreadc K).1).symm
  have hgreenH : ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ GH p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (nH : M → ℝ) p * test p) ds ∧
      (∫ p, GH p (ContGrad.grad (I e) test p) ∂dA) =
        ∫ p, (nH : M → ℝ) p * test p ∂ds := by
    intro test htest htestc
    have htestLp : MemLp test 2 ds :=
      htest.continuous.memLp_of_hasCompactSupport htestc
    obtain ⟨hpe, hpb, hlap, hP⟩ :=
      RiemannianPoissonPhysicalLimitGreen.green_of_joint_limits
        e metric C hb hE P Q R a ha scale g u vp T q hu hvp hn hT
          htest htestc
    obtain ⟨hce, hcorr, hcb, hC⟩ := hgreenC htest htestc
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu test
    have hsub := subtract_green_conormal dA ds (T q) nc htestLp
      hpe hce hlap hcorr hsource hP hC
    simpa only [fP, GP, fH, GH, nH, WeakCovectorPairing.pair_mvfderiv,
      Pi.sub_apply, sub_apply] using hsub
  obtain ⟨fr, Gr, _ur, _hur, _hdr, _hconvr, _hhaar, _hscalar, _hfr,
    _hGr, _henergy, hreadr, hpairr, hweakr⟩ := hrep w
  have hsame : fH =ᵐ[dA] fr := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (by fun_prop)
    let : LocallyCompactSpace (EuclideanHalfSpace 2) := hclosed.locallyCompactSpace
    let : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
    have hx := (ae_eq_restrict_iUnion_iff (μ := dA) (compactCovering M)
      fH fr).2 (fun k ↦ (hreadH
        ⟨compactCovering M k, isCompact_compactCovering M k⟩).trans
          (hreadr ⟨compactCovering M k, isCompact_compactCovering M k⟩).1.symm)
    simpa only [iUnion_compactCovering, Measure.restrict_univ] using hx
  have hgrad : ∀ᵐ p ∂dA, GH p = Gr p := by
    have hx : fH =ᵐ[(Pointwise.riemannianMeasure (I e) (mu e) (b e)).withDensity
        (Pointwise.wt (fun _ : M ↦ 1) 0)] fr := by
      rw [Pointwise.wt_one]
      change fH =ᵐ[dA.withDensity (1 : M → ENNReal)] fr
      rw [withDensity_one]
      exact hsame
    have hy := hdiffH.gradient_unique (I e) (mu e) (b e) hweakr
      measurable_const (fun _ ↦ zero_lt_one) 0 hx 1
    change ∀ᵐ p ∂dA.withDensity (1 : M → ENNReal), GH p = Gr p at hy
    rw [withDensity_one] at hy
    exact hy
  have hpairH (test : RobinEnergySeminorm.Test (I e) dA ds) :
      inner ℝ w (test : RobinEnergyCompletion.Space (I e) dA ds) =
        inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) +
        inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
          (RobinEnergyCompletion.boundary (I e) dA ds
            (test : RobinEnergyCompletion.Space (I e) dA ds)) := by
    have hp := hpairr test
    have hg := hgreenH (RobinEnergySeminorm.regular (I e) dA ds test)
      (RobinEnergySeminorm.compact (I e) dA ds test)
    have heval : (fun p ↦ Gr p (ContGrad.grad (I e)
        (RobinEnergySeminorm.fn (I e) dA ds test) p)) =ᵐ[dA]
        fun p ↦ GH p (ContGrad.grad (I e)
          (RobinEnergySeminorm.fn (I e) dA ds test) p) :=
      hgrad.mono fun p hp ↦ congrArg
        (fun z : TangentSpace (I e) p →L[ℝ] ℝ ↦ z
          (ContGrad.grad (I e) (RobinEnergySeminorm.fn (I e) dA ds test) p)) hp.symm
    have hninner : inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
        (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (nH : M → ℝ) p * RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    have hbinner : inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
        (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
          RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    calc
      _ = (∫ p, Gr p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := hp.2
      _ = (∫ p, GH p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [integral_congr_ae heval]
      _ = (∫ p, (nH : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [hg.2.2]
      _ = _ := by rw [← hninner, ← hbinner]
  have henergyH : ‖w‖ ^ 2 = (∫ p, ‖GH p‖ ^ 2 ∂dA) +
      ∫ p, ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p) ^ 2 ∂ds := by
    rw [_henergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with p hp
    rw [hp]
  have hPoissonInterior : HasPoissonInteriorEquation e dA
      (finiteBoundaryCompactRegion e C P).carrier rho GP := by
    intro test
    let testFn := DirichletEnergySeminorm.fn (I e) dA test
    have hgreen :=
      FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_canonical_global
        e C hE P Q R a ha scale g u vp hu hvp
        ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
        (DirichletEnergySeminorm.compact (I e) dA test)
        (fun p hp ↦
          (show ↥(DirichletEnergyTests.tests (M := M) (I e)) from test).property.2.2 p hp)
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu testFn
    have hlapPair :=
      RiemannianPoissonPhysicalLimitGreen.compactTest_inner_laplacian_eq_integral
        e hE C u
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)
    let lapFn : M → ℝ :=
      ((show Lp ℝ 2 native from lap) : M → ℝ)
    change inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
      ∫ p, lapFn p * testFn p ∂dA at hlapPair
    have hinner : -inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
        ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
          rho p * testFn p ∂dA := by
      calc
        -inner ℝ
            (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
              (DirichletEnergySeminorm.regular (I e) dA test).continuous
              (DirichletEnergySeminorm.compact (I e) dA test)) lap =
            -(∫ p, lapFn p * testFn p ∂dA) := by
              rw [hlapPair]
        _ = ∫ p, -(lapFn p * testFn p) ∂dA := by
              rw [integral_neg]
        _ = ∫ p,
            (((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
              testFn p) ∂dA := integral_congr_ae hsource.symm
        _ = ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
            rho p * testFn p ∂dA := by
              have hind : (fun p ↦
                  ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
                    testFn p) =
                  (finiteBoundaryCompactRegion e C P).carrier.indicator
                    (fun p ↦ rho p * testFn p) := by
                funext p
                by_cases hp : p ∈ (finiteBoundaryCompactRegion e C P).carrier <;>
                  simp [hp]
              rw [hind]
              exact integral_indicator
                (finiteBoundaryCompactRegion e C P).isCompact_carrier.measurableSet
    refine ⟨?_, ?_⟩
    · simpa only [GP, WeakCovectorPairing.pair_mvfderiv] using
        FullChartIntrinsicPoissonLimitGreen.integrable_weak_energy_compact_test
          e vp ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
            (DirichletEnergySeminorm.compact (I e) dA test)
    · simpa only [GP, testFn, WeakCovectorPairing.pair_mvfderiv] using
        hgreen.trans hinner
  have hcarrier : IsBoundaryGreenCarrier e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH u :=
    ⟨vp, fc, Gc, hvp, rfl, rfl, hPoissonInterior, hlocalGreenC⟩
  have hcarrierFixed : IsBoundaryGreenCarrierAtRadius e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH u chart z0 radius :=
    ⟨vp, fc, Gc, hvp, rfl, rfl, hPoissonInterior, hlocalGreenC,
      hradius, hfixedC, hfixedGreenC, hfixedCutoffsC⟩
  have hdecomp : HasBoundaryGreenDecomposition e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH := ⟨u, hcarrier⟩
  refine ⟨w₀, w, fH, GH, nH, u, hwdef, hboundary, hcorrection,
    ⟨Tr, hTr, hreadH, hdiffH, hGH, henergyH, hpairH, hgreenH⟩,
      hdecomp, hcarrier, hcarrierFixed, ?_⟩
  obtain ⟨Tb, ⟨hcompact, hreads⟩, _hunique⟩ :=
    RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace
      e (mu e) C metric continuous_const (fun _ ↦ zero_lt_one) hb (δ := 0)
  refine ⟨Tb, hcompact, hreads, ?_⟩
  exact RiemannianPoissonW12BoundaryReturn.trace_limit_eq_physical_of_reads
    e (mu e) C metric hb P Q R continuous_const (fun _ ↦ zero_lt_one)
      A Tb hreads a ha v
        (RiemannianCompatibleWeakToW12.toWeak
          (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u) hv


set_option maxHeartbeats 10000000 in
/-- For a finite family of boundary charts, every physical `H³⁄²` datum has
one harmonic Robin lift and one identified Poisson carrier that retain all
correction radii, together with the global Green identity and physical trace. -/
theorem exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary_family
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ radius : κ → ℝ, (∀ i, 0 < radius i) ∧
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
      ∃ u : X e C hE,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        (let native := MS.mu0 (M := M) (I e) (mu e) (b e)
            (fun _ : M ↦ 1) (0 + 2)
         let lap := RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u
         let rho : M → ℝ := fun p ↦
            -((show Lp ℝ 2 native from lap) : M → ℝ) p
         RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily
           e metric dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
             chart z0 radius
             (by
               change ∀ᵐ p ∂boundaryMeasure e C metric hb,
                 p ∈ (I e).boundary M
               rw [← (boundaryMeasure_spec e C metric hb).2.1]
               exact ae_restrict_mem hb.measurableSet) w₀) ∧
        HasHarmonicGlobalConormal e dA ds w f G n ∧
        HasBoundaryGreenDecomposition e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G ∧
        IsBoundaryGreenCarrier e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G u ∧
        (∀ i, IsBoundaryGreenCarrierAtRadius e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G u
          (chart i) (z0 i) (radius i)) ∧
        HasPhysicalPoissonTrace e metric C hb hE u
          (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  letI : IsFiniteMeasureOnCompacts ds := inferInstance
  letI : InnerProductSpace ℝ
      (RobinEnergyCompletion.Space (I e) dA ds) :=
    RobinEnergyCompletion.instInnerProductSpace (I e) dA ds
  obtain ⟨radius, hradius, hcore⟩ :=
    RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary_family
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A v
  obtain ⟨a, ha, hall⟩ := hcore P Q R hE scale A
  obtain ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, hc⟩ := hall v
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨vp, hvp⟩ := Quotient.exists_rep
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
  change (SeparationQuotient.mk vp :
    WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hvp
  let native := MS.mu0 (M := M) (I e) (mu e) (b e)
    (fun _ : M ↦ 1) (0 + 2)
  let lap := RiemannianCompatibleWeakW22.laplacian
    (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
      (C.fullAtlas (I e)) u
  let rho : M → ℝ := fun p ↦
    -((show Lp ℝ 2 native from lap) : M → ℝ) p
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily
    e metric dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
      chart z0 radius _ w₀ at hc
  have hcRetained := hc
  obtain ⟨Tc, wc, fc, Gc, Ac, D, z, nc, hTc, hreadc, hcw, hpair,
    hdiff, hGc, _henergyC, hcarrier, hlocalGreenC, hfixedFamily, hgreenC⟩ := hc
  obtain ⟨Tr, hTr, hrep⟩ :=
    RiemannianRobinWeakRepresentative.exists_representative
      e metric C hb hcomponent
  let fP : M → ℝ := (raw (I e) (mu e) (b e) vp).1
  let GP : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ :=
    (raw (I e) (mu e) (b e) vp).2
  let fH := fP - fc
  let GH := GP - Gc
  let nH := T q - nc
  have hdiffP : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fP GP :=
    (WeakW12Carrier.data (I e) (mu e) (b e) vp).weak
  have hdiffH : WeakFirstChartSemantics.HasWeakDifferential
      (I e) (mu e) (b e) fH GH := by
    exact hdiffP.sub (I e) (mu e) (b e) hdiff
  have hGP : MemLp (fun p ↦ ‖GP p‖) 2 dA := by
    have h := (WeakW12Carrier.data
      (I e) (mu e) (b e) vp).gradient_mem
    have hunit : MS.mu1 (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 = dA := by
      change (Pointwise.riemannianMeasure (M := M)
        (I e) (mu e) (b e)).withDensity
          (Pointwise.wt (fun _ : M ↦ 1) (2 * 0 + 2)) = dA
      rw [Pointwise.wt_one]
      exact withDensity_one
    rw [hunit] at h
    simpa only [GP, dA] using h
  have hGH : MemLp (fun p ↦ ‖GH p‖) 2 dA := by
    have hm : AEStronglyMeasurable (fun p ↦ ‖GH p‖) dA := by
      simpa only [withDensity_one, dA] using
        (hdiffH.norm_measurable (I e) (mu e) (b e) 1)
    apply (hGP.add hGc).of_le
      hm
    filter_upwards [] with p
    calc
      ‖‖GP p - Gc p‖‖ = ‖GP p - Gc p‖ :=
        Real.norm_of_nonneg (norm_nonneg
          (show TangentSpace (I e) p →L[ℝ] ℝ from GP p - Gc p))
      _ ≤ ‖GP p‖ + ‖Gc p‖ := by
        exact norm_sub_le (GP p)
          (show TangentSpace (I e) p →L[ℝ] ℝ from Gc p)
      _ = ‖‖GP p‖ + ‖Gc p‖‖ := by
        rw [Real.norm_of_nonneg
          (add_nonneg (norm_nonneg (GP p)) (norm_nonneg (Gc p)))]
  have hv' : Tendsto
      (familySum e (mu e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g)
      atTop (𝓝 (SeparationQuotient.mk vp)) := by
    simpa only [hvp] using hv
  have hreadP : RobinEnergyLocalReading.Reads (I e) dA ds Tr w₀ fP := by
    intro K
    let SR : WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val) :=
      SeparationQuotient.liftCLM
        (WeakW12UnitLocalReading.restriction (I e) (mu e) (b e) K.val)
        (fun _ _ h ↦
          (h.map (WeakW12UnitLocalReading.restriction
            (I e) (mu e) (b e) K.val).continuous).eq)
    have hleft : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (Tr K w₀)) :=
      (Tr K).continuous.continuousAt.tendsto.comp hw
    have hright : Tendsto (fun N ↦ SR
        (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      SR.continuous.continuousAt.tendsto.comp hv'
    have hseq (N : ℕ) : Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds) =
        SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) := by
      apply Lp.ext
      have hL : ((Tr K
          (familyTest e C P Q R dA ds a ha scale g N :
            RobinEnergyCompletion.Space (I e) dA ds)) : M → ℝ) =ᵐ[
            dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        rw [hTr K]
        exact RobinEnergyTestLocalL2.reading_ae
          (I e) dA ds K.val K.property
            (familyTest e C P Q R dA ds a ha scale g N)
      have hV : ((SR (familySum e (mu e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale g N) :
            Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val]
          finitePoissonScalar e C P Q R a ha scale g N := by
        simpa only [SR, familySum, SeparationQuotient.liftCLM_mk,
          RiemannianPoissonW12BoundaryReturn.raw_familySumWeak_fn]
          using WeakW12UnitLocalReading.restriction_ae
            (I e) (mu e) (b e) K.val
              (familySumWeak e (mu e) C P Q R continuous_const
                (fun _ ↦ zero_lt_one) a ha scale g N)
      exact hL.trans hV.symm
    have hright' : Tendsto (fun N ↦ Tr K
        (familyTest e C P Q R dA ds a ha scale g N :
          RobinEnergyCompletion.Space (I e) dA ds))
        atTop (𝓝 (SR (SeparationQuotient.mk vp))) :=
      hright.congr' (Eventually.of_forall fun N ↦ (hseq N).symm)
    have hlim : Tr K w₀ = SR (SeparationQuotient.mk vp) :=
      tendsto_nhds_unique hleft hright'
    have hVlim : ((SR (SeparationQuotient.mk vp) :
        Lp ℝ 2 (dA.restrict K.val)) : M → ℝ) =ᵐ[dA.restrict K.val] fP := by
      simpa only [SR, SeparationQuotient.liftCLM_mk, fP] using
        WeakW12UnitLocalReading.restriction_ae
          (I e) (mu e) (b e) K.val vp
    rw [hlim]
    exact hVlim.symm
  have hreadH : RobinEnergyLocalReading.Reads (I e) dA ds Tr w fH := by
    intro K
    simpa only [fH, hwdef] using
      (RobinHarmonicLocalReading.reading (I e) (mu e) (b e) ds
      (by
        change ∀ᵐ p ∂boundaryMeasure e C metric hb,
          p ∈ (I e).boundary M
        rw [← (boundaryMeasure_spec e C metric hb).2.1]
        exact ae_restrict_mem hb.measurableSet)
      K.property (Tr K) (hTr K) (Tc K) (hTc K) w₀ wc hcw fP fc
      (hreadP K).symm (hreadc K).1).symm
  have hgreenH : ∀ {test : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 test → HasCompactSupport test →
      Integrable (fun p ↦ GH p (ContGrad.grad (I e) test p)) dA ∧
      Integrable (fun p ↦ (nH : M → ℝ) p * test p) ds ∧
      (∫ p, GH p (ContGrad.grad (I e) test p) ∂dA) =
        ∫ p, (nH : M → ℝ) p * test p ∂ds := by
    intro test htest htestc
    have htestLp : MemLp test 2 ds :=
      htest.continuous.memLp_of_hasCompactSupport htestc
    obtain ⟨hpe, hpb, hlap, hP⟩ :=
      RiemannianPoissonPhysicalLimitGreen.green_of_joint_limits
        e metric C hb hE P Q R a ha scale g u vp T q hu hvp hn hT
          htest htestc
    obtain ⟨hce, hcorr, hcb, hC⟩ := hgreenC htest htestc
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu test
    have hsub := subtract_green_conormal dA ds (T q) nc htestLp
      hpe hce hlap hcorr hsource hP hC
    simpa only [fP, GP, fH, GH, nH, WeakCovectorPairing.pair_mvfderiv,
      Pi.sub_apply, sub_apply] using hsub
  obtain ⟨fr, Gr, _ur, _hur, _hdr, _hconvr, _hhaar, _hscalar, _hfr,
    _hGr, _henergy, hreadr, hpairr, hweakr⟩ := hrep w
  have hsame : fH =ᵐ[dA] fr := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (by fun_prop)
    let : LocallyCompactSpace (EuclideanHalfSpace 2) := hclosed.locallyCompactSpace
    let : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
    have hx := (ae_eq_restrict_iUnion_iff (μ := dA) (compactCovering M)
      fH fr).2 (fun k ↦ (hreadH
        ⟨compactCovering M k, isCompact_compactCovering M k⟩).trans
          (hreadr ⟨compactCovering M k, isCompact_compactCovering M k⟩).1.symm)
    simpa only [iUnion_compactCovering, Measure.restrict_univ] using hx
  have hgrad : ∀ᵐ p ∂dA, GH p = Gr p := by
    have hx : fH =ᵐ[(Pointwise.riemannianMeasure (I e) (mu e) (b e)).withDensity
        (Pointwise.wt (fun _ : M ↦ 1) 0)] fr := by
      rw [Pointwise.wt_one]
      change fH =ᵐ[dA.withDensity (1 : M → ENNReal)] fr
      rw [withDensity_one]
      exact hsame
    have hy := hdiffH.gradient_unique (I e) (mu e) (b e) hweakr
      measurable_const (fun _ ↦ zero_lt_one) 0 hx 1
    change ∀ᵐ p ∂dA.withDensity (1 : M → ENNReal), GH p = Gr p at hy
    rw [withDensity_one] at hy
    exact hy
  have hpairH (test : RobinEnergySeminorm.Test (I e) dA ds) :
      inner ℝ w (test : RobinEnergyCompletion.Space (I e) dA ds) =
        inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) +
        inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
          (RobinEnergyCompletion.boundary (I e) dA ds
            (test : RobinEnergyCompletion.Space (I e) dA ds)) := by
    have hp := hpairr test
    have hg := hgreenH (RobinEnergySeminorm.regular (I e) dA ds test)
      (RobinEnergySeminorm.compact (I e) dA ds test)
    have heval : (fun p ↦ Gr p (ContGrad.grad (I e)
        (RobinEnergySeminorm.fn (I e) dA ds test) p)) =ᵐ[dA]
        fun p ↦ GH p (ContGrad.grad (I e)
          (RobinEnergySeminorm.fn (I e) dA ds test) p) :=
      hgrad.mono fun p hp ↦ congrArg
        (fun z : TangentSpace (I e) p →L[ℝ] ℝ ↦ z
          (ContGrad.grad (I e) (RobinEnergySeminorm.fn (I e) dA ds test) p)) hp.symm
    have hninner : inner ℝ nH (RobinEnergyCompletion.boundary (I e) dA ds
        (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (nH : M → ℝ) p * RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    have hbinner : inner ℝ (RobinEnergyCompletion.boundary (I e) dA ds w)
        (RobinEnergyCompletion.boundary (I e) dA ds
          (test : RobinEnergyCompletion.Space (I e) dA ds)) =
        ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
          RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
      rw [L2.inner_def]
      simp only [Real.inner_apply]
      apply integral_congr_ae
      filter_upwards [RobinEnergyCompletion.boundary_coe_ae
        (I e) dA ds test] with p hp
      rw [hp]
    calc
      _ = (∫ p, Gr p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := hp.2
      _ = (∫ p, GH p (ContGrad.grad (I e)
            (RobinEnergySeminorm.fn (I e) dA ds test) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [integral_congr_ae heval]
      _ = (∫ p, (nH : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds) +
          ∫ p, (RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p *
            RobinEnergySeminorm.fn (I e) dA ds test p ∂ds := by
          rw [hg.2.2]
      _ = _ := by rw [← hninner, ← hbinner]
  have henergyH : ‖w‖ ^ 2 = (∫ p, ‖GH p‖ ^ 2 ∂dA) +
      ∫ p, ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) p) ^ 2 ∂ds := by
    rw [_henergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [hgrad] with p hp
    rw [hp]
  have hPoissonInterior : HasPoissonInteriorEquation e dA
      (finiteBoundaryCompactRegion e C P).carrier rho GP := by
    intro test
    let testFn := DirichletEnergySeminorm.fn (I e) dA test
    have hgreen :=
      FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_canonical_global
        e C hE P Q R a ha scale g u vp hu hvp
        ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
        (DirichletEnergySeminorm.compact (I e) dA test)
        (fun p hp ↦
          (show ↥(DirichletEnergyTests.tests (M := M) (I e)) from test).property.2.2 p hp)
    have hsource := correctionSource_mul_ae_eq_neg_laplacian_mul
      e C P Q R hE a ha scale g u hu testFn
    have hlapPair :=
      RiemannianPoissonPhysicalLimitGreen.compactTest_inner_laplacian_eq_integral
        e hE C u
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)
    let lapFn : M → ℝ :=
      ((show Lp ℝ 2 native from lap) : M → ℝ)
    change inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
      ∫ p, lapFn p * testFn p ∂dA at hlapPair
    have hinner : -inner ℝ
        (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
          (DirichletEnergySeminorm.regular (I e) dA test).continuous
          (DirichletEnergySeminorm.compact (I e) dA test)) lap =
        ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
          rho p * testFn p ∂dA := by
      calc
        -inner ℝ
            (FullChartIntrinsicPoissonLimitGreen.compactTestToL2 e testFn
              (DirichletEnergySeminorm.regular (I e) dA test).continuous
              (DirichletEnergySeminorm.compact (I e) dA test)) lap =
            -(∫ p, lapFn p * testFn p ∂dA) := by
              rw [hlapPair]
        _ = ∫ p, -(lapFn p * testFn p) ∂dA := by
              rw [integral_neg]
        _ = ∫ p,
            (((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
              testFn p) ∂dA := integral_congr_ae hsource.symm
        _ = ∫ p in (finiteBoundaryCompactRegion e C P).carrier,
            rho p * testFn p ∂dA := by
              have hind : (fun p ↦
                  ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) p *
                    testFn p) =
                  (finiteBoundaryCompactRegion e C P).carrier.indicator
                    (fun p ↦ rho p * testFn p) := by
                funext p
                by_cases hp : p ∈ (finiteBoundaryCompactRegion e C P).carrier <;>
                  simp [hp]
              rw [hind]
              exact integral_indicator
                (finiteBoundaryCompactRegion e C P).isCompact_carrier.measurableSet
    refine ⟨?_, ?_⟩
    · simpa only [GP, WeakCovectorPairing.pair_mvfderiv] using
        FullChartIntrinsicPoissonLimitGreen.integrable_weak_energy_compact_test
          e vp ((DirichletEnergySeminorm.regular (I e) dA test).of_le (by norm_num))
            (DirichletEnergySeminorm.compact (I e) dA test)
    · simpa only [GP, testFn, WeakCovectorPairing.pair_mvfderiv] using
        hgreen.trans hinner
  have hcarrier : IsBoundaryGreenCarrier e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH u :=
    ⟨vp, fc, Gc, hvp, rfl, rfl, hPoissonInterior, hlocalGreenC⟩
  have hcarrierFixed (i) : IsBoundaryGreenCarrierAtRadius e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH u
        (chart i) (z0 i) (radius i) :=
    ⟨vp, fc, Gc, hvp, rfl, rfl, hPoissonInterior, hlocalGreenC,
      hradius i, (hfixedFamily i).fixed,
      ⟨(hfixedFamily i).green, (hfixedFamily i).poisson⟩,
      (hfixedFamily i).cutoffs⟩
  have hdecomp : HasBoundaryGreenDecomposition e C hE
      (finiteBoundaryCompactRegion e C P).carrier fH GH := ⟨u, hcarrier⟩
  refine ⟨w₀, w, fH, GH, nH, u, hwdef, hboundary, hcorrection, hcRetained,
    ⟨Tr, hTr, hreadH, hdiffH, hGH, henergyH, hpairH, hgreenH⟩,
      hdecomp, hcarrier, hcarrierFixed, ?_⟩
  obtain ⟨Tb, ⟨hcompact, hreads⟩, _hunique⟩ :=
    RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace
      e (mu e) C metric continuous_const (fun _ ↦ zero_lt_one) hb (δ := 0)
  refine ⟨Tb, hcompact, hreads, ?_⟩
  exact RiemannianPoissonW12BoundaryReturn.trace_limit_eq_physical_of_reads
    e (mu e) C metric hb P Q R continuous_const (fun _ ↦ zero_lt_one)
      A Tb hreads a ha v
        (RiemannianCompatibleWeakToW12.toWeak
          (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u) hv

set_option maxHeartbeats 10000000 in
/-- Compatibility wrapper retaining the earlier public interface. -/
theorem exists_harmonic_lift_global_green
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        HasHarmonicGlobalConormal e dA ds w f G n ∧
        HasBoundaryGreenDecomposition e C hE
          (finiteBoundaryCompactRegion e C P).carrier f G := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A v
  obtain ⟨w₀, w, f, G, n, _u, hw, hboundary, hcorrection,
      hglobal, hdecomp, _hcarrier, _htrace⟩ :=
    exists_harmonic_lift_global_green_with_physical_trace
      e metric C hb hcomponent hM P Q R hE scale A v
  exact ⟨w₀, w, f, G, n, hw, hboundary, hcorrection, hglobal, hdecomp⟩

end SteklovLean.RiemannianPoissonHarmonicGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.norm_sq_eq_conormal_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.norm_sq_eq_conormal_boundary

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.norm_sq_le_conormal_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.norm_sq_le_conormal_boundary

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.gradient_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.gradient_energy_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.exists_compact_scalar_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.exists_compact_scalar_mass_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrier

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.subtract_green_of_neg_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.subtract_green_of_neg_source

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.subtract_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.subtract_green_conormal

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.correctionSource_mul_ae_eq_neg_laplacian_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.correctionSource_mul_ae_eq_neg_laplacian_mul

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius.to_isBoundaryGreenCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius.to_isBoundaryGreenCarrier

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary_family
