module

public import SteklovLean.FullChartIntrinsicFinitePoissonGreen
public import SteklovLean.RiemannianPoissonWeakEnergyLimit
public import SteklovLean.WeakSupportedVolume

@[expose] public section

/-! # Green identity for the completed intrinsic Poisson element

This file passes the already proved physical Green identity for every finite
Fourier truncation to the joint intrinsic `W²,²` / weak `W¹,²` limit.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartIntrinsicPoissonLimitGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartPoissonFiniteTrace
open FullChartIntrinsicFiniteGreen FullChartIntrinsicFinitePoissonGreen
open FiniteCircleSobolevSynthesis FullChartAffineWeakJet
open RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open RiemannianPoissonWeakEnergyLimit RiemannianPoissonW22W12Bridge
open WeakW12Carrier WeakCovectorPairing

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "mu" => Module.Basis.addHaar (halfSpaceBasis e)
local notation "rm" => Pointwise.riemannianMeasure I mu b

/-- A compact continuous physical test as an element of the native unit-weight
`L²` space in which the completed Laplacian takes values. -/
def compactTestToL2 (f : M → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) := by
  letI : IsFiniteMeasureOnCompacts
      (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) :=
    MS.isFiniteMeasureOnCompacts_mu0 I mu b (fun _ : M ↦ 1) (0 + 2)
      continuous_const (fun _ ↦ zero_lt_one)
  have hn : MemLp f 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) := by
    exact hf.memLp_of_hasCompactSupport hfc
  exact hn.toLp f

/-- The canonical native `L²` class retains the original compact test almost
everywhere. -/
theorem compactTestToL2_coe_ae (f : M → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ((compactTestToL2 e f hf hfc :
      Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2))) : M → ℝ) =ᵐ[
        MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)] f := by
  unfold compactTestToL2
  exact MemLp.coeFn_toLp _

/-- The limiting weak Dirichlet pairing against a compact `C¹` test is
genuinely integrable in the physical area measure. -/
theorem integrable_weak_energy_compact_test
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f) :
    Integrable (fun p ↦
      pair I p ((raw I mu b v).2 p) (mvfderiv I f p)) rm := by
  letI : IsFiniteMeasureOnCompacts
      (MS.mu0 I mu b (fun _ : M ↦ 1) 0) :=
    MS.isFiniteMeasureOnCompacts_mu0 I mu b (fun _ : M ↦ 1) 0
      continuous_const (fun _ ↦ zero_lt_one)
  letI : IsFiniteMeasureOnCompacts
      (MS.mu1 I mu b (fun _ : M ↦ 1) 0) :=
    MS.isFiniteMeasureOnCompacts_mu1 I mu b (fun _ : M ↦ 1) 0
      continuous_const (fun _ ↦ zero_lt_one)
  let ft : MS.C1dT I mu b (fun _ : M ↦ 1) 0 :=
    ⟨f, ContGrad.mem_C1d_of_contMDiff I mu b (fun _ : M ↦ 1) 0 hf hfc⟩
  let w : Carrier I mu b (fun _ : M ↦ 1) 0 :=
    WeakW12Classical.toWeakRaw I mu b ft
  have hwraw : raw I mu b w = (f, mvfderiv I f) :=
    WeakW12Classical.raw_toWeakRaw I mu b ft
  have hi := WeakCompactEnergy.integrable_pair I mu b
    continuous_const (fun _ ↦ zero_lt_one) hfc v w
  have hi' : Integrable (fun p ↦
      pair I p ((raw I mu b v).2 p) (mvfderiv I f p))
      ((Pointwise.riemannianMeasure I mu b).restrict (tsupport f)) := by
    exact hi.congr (Eventually.of_forall fun p ↦ by rw [hwraw])
  exact (WeakSupportedVolume.integrable_integral_of_zero_off
    rm hfc.measurableSet hi' (Eventually.of_forall fun p hp ↦ by
      rw [WeakCompactSupport.differential_zero_off_support I hp]
      simp [pair, dual])).1

/-- The physical Dirichlet pairings of the finite Poisson functions converge
globally against a compactly supported `C¹` test. -/
theorem tendsto_finitePoisson_physical_energy
    (hE : Module.finrank ℝ E = 2)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space I mu b (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        I mu b C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun N ↦ ∫ p,
      inner ℝ (ContGrad.grad I
        (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) atTop
      (nhds (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm)) := by
  letI : IsFiniteMeasureOnCompacts
      (MS.mu0 I mu b (fun _ : M ↦ 1) 0) :=
    MS.isFiniteMeasureOnCompacts_mu0 I mu b (fun _ : M ↦ 1) 0
      continuous_const (fun _ ↦ zero_lt_one)
  letI : IsFiniteMeasureOnCompacts
      (MS.mu1 I mu b (fun _ : M ↦ 1) 0) :=
    MS.isFiniteMeasureOnCompacts_mu1 I mu b (fun _ : M ↦ 1) 0
      continuous_const (fun _ ↦ zero_lt_one)
  let ft : MS.C1dT I mu b (fun _ : M ↦ 1) 0 :=
    ⟨f, ContGrad.mem_C1d_of_contMDiff I mu b (fun _ : M ↦ 1) 0
      hf hfc⟩
  let w : Carrier I mu b (fun _ : M ↦ 1) 0 :=
    WeakW12Classical.toWeakRaw I mu b ft
  have hlim := tendsto_finitePoisson_energy_on
    e mu C (fun _ : M ↦ 1) 0 hE continuous_const
      (fun _ ↦ zero_lt_one) P Q R a ha scale g u v w hu hv hfc
  have hwraw : raw I mu b w = (f, mvfderiv I f) := by
    exact WeakW12Classical.raw_toWeakRaw I mu b ft
  have hfinite (N : ℕ) :
      (∫ p, inner ℝ
        (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) =
      ∫ p in tsupport f, pair I p ((raw I mu b w).2 p)
        (mvfderiv I (finitePoissonScalar e C P Q R a ha scale g N) p) ∂rm := by
    have hz : ∀ p, p ∉ tsupport f →
        inner ℝ
          (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
          (ContGrad.grad I f p) = 0 := by
      intro p hp
      rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hp]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := rm) hz]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [hwraw]
    change inner ℝ _ _ = pair I p (mvfderiv I f p)
      (mvfderiv I (finitePoissonScalar e C P Q R a ha scale g N) p)
    rw [pair_eq_inner]
    exact real_inner_comm _ _
  have hlimit :
      (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm) =
      ∫ p in tsupport f, pair I p ((raw I mu b w).2 p)
        ((raw I mu b v).2 p) ∂rm := by
    have hz : ∀ p, p ∉ tsupport f →
        pair I p ((raw I mu b v).2 p) (mvfderiv I f p) = 0 := by
      intro p hp
      rw [WeakCompactSupport.differential_zero_off_support I hp]
      simp [pair, dual]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := rm) hz]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [hwraw]
    exact pair_symm I p _ _
  rw [hlimit]
  exact hlim.congr (fun N ↦ (hfinite N).symm)

/-- The classical Laplacian pairings of the finite Poisson functions converge
to the `L²` pairing with the completed intrinsic Laplacian.  The test is given
as an actual native `L²` class together with its representative equality. -/
theorem tendsto_finitePoisson_physical_laplacian_pairing
    (hE : Module.finrank ℝ E = 2)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (z : Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)))
    {f : M → ℝ} (hz : (z : M → ℝ) =ᵐ[
      MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)] f) :
    Tendsto (fun N ↦ ∫ p,
      RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p
          ∂MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) atTop
      (nhds (inner ℝ z
        (RiemannianCompatibleWeakW22.laplacian
          I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I) u))) := by
  have hlim := tendsto_laplacian_pairing
    e mu C (fun _ : M ↦ 1) 0 hE continuous_const
      (fun _ ↦ zero_lt_one) P Q R a ha scale g u hu z
  have hfinite (N : ℕ) :
      inner ℝ z
        (show Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.traceToW02
            I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)
            (familyCarrier e mu C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) P Q R
              a ha scale g N)) =
      ∫ p, RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p
          ∂MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz, traceToW02_familyCarrier_ae
      e mu C (fun _ : M ↦ 1) 0 hE continuous_const
        (fun _ ↦ zero_lt_one) P Q R a ha scale g N] with p hp hΔ
    rw [hp, hΔ]
    simp only [RCLike.inner_apply, conj_trivial]
  exact hlim.congr (fun N ↦ hfinite N)

/-- Green's identity for the completed intrinsic Poisson element.  The left
side uses any actual weak `W¹,²` representative of the continuous first-order
reading of the `W²,²` limit; the right side uses the completed Laplacian and
an `L²` class represented by the same compact `C¹` test. -/
theorem green_poissonLimit_zeroBoundary
    (hE : Module.finrank ℝ E = 2)
    {r s : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (S : Fin s → Patch I C)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space I mu b (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        I mu b C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (S i).region)
    (z : Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)))
    (hz : (z : M → ℝ) =ᵐ[MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)] f) :
    (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm) =
      -inner ℝ z
        (RiemannianCompatibleWeakW22.laplacian
          I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I) u) := by
  have henergy := tendsto_finitePoisson_physical_energy
    e C hE P Q R a ha scale g u v hu hv hf hfc
  have hlap := tendsto_finitePoisson_physical_laplacian_pairing
    e C hE P Q R a ha scale g u hu z hz
  have hfinite (N : ℕ) :
      (∫ p, inner ℝ
        (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) =
      -(∫ p, RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p
          ∂MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) := by
    have hgreen := (green_finitePoissonScalar_zeroBoundary
      e C P Q R S a ha scale g N hf hfzero hcover).2.2
    rw [RiemannianCompatiblePhysicalLaplacian.unit_measure
      I mu b (0 + 2)]
    exact hgreen
  have hneg := hlap.neg
  have hsame := henergy.congr' (Eventually.of_forall hfinite)
  exact tendsto_nhds_unique hsame hneg

/-- Canonical form of the completed Green identity: the `L²` test class is
constructed directly from the compact `C¹` test and is no longer an input. -/
theorem green_poissonLimit_zeroBoundary_canonical
    (hE : Module.finrank ℝ E = 2)
    {r s : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (S : Fin s → Patch I C)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space I mu b (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        I mu b C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (S i).region) :
    (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm) =
      -inner ℝ (compactTestToL2 e f hf.continuous hfc)
        (RiemannianCompatibleWeakW22.laplacian
          I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I) u) := by
  exact green_poissonLimit_zeroBoundary e C hE P Q R S a ha scale g
    u v hu hv hf hfc hfzero hcover
    (compactTestToL2 e f hf.continuous hfc)
    (compactTestToL2_coe_ae e f hf.continuous hfc)

/-- Green's identity for the completed intrinsic Poisson element against an
arbitrary compactly supported `C¹` zero-boundary test.  Unlike the earlier
interface, this theorem has no hypothesis that the test support be covered
by boundary charts. -/
theorem green_poissonLimit_zeroBoundary_global
    (hE : Module.finrank ℝ E = 2)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space I mu b (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        I mu b C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (z : Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)))
    (hz : (z : M → ℝ) =ᵐ[MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)] f) :
    (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm) =
      -inner ℝ z
        (RiemannianCompatibleWeakW22.laplacian
          I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I) u) := by
  have henergy := tendsto_finitePoisson_physical_energy
    e C hE P Q R a ha scale g u v hu hv hf hfc
  have hlap := tendsto_finitePoisson_physical_laplacian_pairing
    e C hE P Q R a ha scale g u hu z hz
  have hfinite (N : ℕ) :
      (∫ p, inner ℝ
        (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) =
      -(∫ p, RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p
          ∂MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) := by
    have hgreen := (green_finitePoissonScalar_zeroBoundary_global
      e C P Q R a ha scale g N hf hfzero).2.2
    rw [RiemannianCompatiblePhysicalLaplacian.unit_measure
      I mu b (0 + 2)]
    exact hgreen
  have hneg := hlap.neg
  have hsame := henergy.congr' (Eventually.of_forall hfinite)
  exact tendsto_nhds_unique hsame hneg

/-- Canonical unconditional Green identity: the compact test is inserted
directly into the native `L²` space. -/
theorem green_poissonLimit_zeroBoundary_canonical_global
    (hE : Module.finrank ℝ E = 2)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)))
    (v : Carrier I mu b (fun _ : M ↦ 1) 0)
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space I mu b (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        I mu b C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0) :
    (∫ p, pair I p ((raw I mu b v).2 p) (mvfderiv I f p) ∂rm) =
      -inner ℝ (compactTestToL2 e f hf.continuous hfc)
        (RiemannianCompatibleWeakW22.laplacian
          I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I) u) := by
  exact green_poissonLimit_zeroBoundary_global e C hE P Q R a ha scale g
    u v hu hv hf hfc hfzero
    (compactTestToL2 e f hf.continuous hfc)
    (compactTestToL2_coe_ae e f hf.continuous hfc)

end SteklovLean.FullChartIntrinsicPoissonLimitGreen

#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.compactTestToL2
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.compactTestToL2_coe_ae
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.integrable_weak_energy_compact_test
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.tendsto_finitePoisson_physical_energy
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.tendsto_finitePoisson_physical_laplacian_pairing
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_canonical
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_global
#print axioms SteklovLean.FullChartIntrinsicPoissonLimitGreen.green_poissonLimit_zeroBoundary_canonical_global
