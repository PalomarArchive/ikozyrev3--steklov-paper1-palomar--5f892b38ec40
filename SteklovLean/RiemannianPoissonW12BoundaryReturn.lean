module

public import SteklovLean.RiemannianPoissonW12Estimate
public import SteklovLean.RiemannianWeakW12CompactTrace
public import SteklovLean.RiemannianBoundaryReturningFamily
public import SteklovLean.RiemannianPhysicalSobolevSpace
public import SteklovLean.BoundaryMeasurePhysicalSobolevDensity
public import SteklovLean.FullChartPoissonBoundaryReturn
public import SteklovLean.FullChartPoissonPhysicalFirstLimit
public import SteklovLean.RobinEnergyW12Approximation
public import SteklovLean.RiemannianRobinHarmonicW12Lift
public import SteklovLean.RiemannianWeakW12TraceCompatibility

@[expose] public section

/-! # Physical boundary return of the intrinsic Poisson W¹˒² limit

The intrinsic Poisson collars constructed without an immersion have the
prescribed physical boundary value.  The proof identifies every finite
approximant under the genuine compact weak trace and then uses continuity on
both sides of the Fourier limit.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW12BoundaryReturn

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open FullChartH32PoissonPlateauPush FullChartPoissonFiniteTrace
open FullChartPoissonBoundaryReturn
open BoundaryMeasureSobolevSpace RiemannianPhysicalSobolevSpace
open BoundaryMeasurePhysicalSobolevDensity
open RiemannianBoundaryReturningFamily RiemannianWeakW12CompactTrace
open FiniteCircleSobolevSynthesis ProductCollarH32PoissonApproximation
open WeakW12Carrier RiemannianPoissonW12Carrier
open RiemannianPoissonW12Estimate
open RobinEnergySeminorm RobinEnergyW12Approximation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
  {rho : M → ℝ} {delta : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := FullChartAffineWeakJet.halfSpaceBasis e
local notation "ν" => boundaryMeasure e C metric hboundary
local notation "BX" => BoundaryL2 e C metric hboundary

/-- The scalar stored by a finite intrinsic family is the literal sum of its
plateau-localized Poisson functions. -/
theorem raw_familySumWeak_fn
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    (raw (I e) mu (b e)
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N)).1 =
      finitePoissonScalar e C P Q R a ha scale g N := by
  funext p
  unfold familySumWeak finitePoissonScalar
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, raw_add,
        raw_localWeak e mu C P Q R hrho hpos (ha i) scale g N i]
      exact congrArg
        (fun z : ℝ ↦ surfacePlateauLocalPoisson e C P Q R
          (ha i) scale g N i p + z) ih

/-- The patch-dependent finite family as one element of the classical
intrinsic `W¹˒²` core. -/
def familyClassical
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) : MS.C1dT (I e) mu (b e) rho delta :=
  ∑ i, localClassical e mu C P Q R (delta := delta) hrho hpos
    (ha i) scale g N i

/-- Passing the classical finite family to the weak carrier commutes with
the finite sum. -/
theorem familySumWeak_eq_toWeakRaw_familyClassical
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N =
      WeakW12Classical.toWeakRaw (I e) mu (b e)
        (familyClassical e mu C P Q R (delta := delta) hrho hpos
          a ha scale g N) := by
  unfold familySumWeak familyClassical
  change (∑ i, (WeakW12Classical.toWeakRawLinear (I e) mu (b e))
    (localClassical e mu C P Q R (delta := delta) hrho hpos
      (ha i) scale g N i)) = _
  rw [← map_sum]
  rfl

/-- The same finite Poisson scalar as an unrestricted compact `C²` Robin
test. -/
def familyTest (dA ν' : Measure M)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) : RobinEnergySeminorm.Test (I e) dA ν' :=
  ⟨finitePoissonScalar e C P Q R a ha scale g N,
    finitePoissonScalar_contMDiff e C P Q R a ha scale g N,
    FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport
      e C P Q R a ha scale g N⟩

/-- The weak reading of the compact `C²` Robin test is exactly the finite
intrinsic Poisson family used in the convergence proof. -/
theorem weakTest_familyTest
    (ν' : Measure M)
    [IsFiniteMeasureOnCompacts ν']
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := M) (I e) mu (b e))]
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    RobinEnergyW12Approximation.weakTest (I e) mu (b e) ν'
        (familyTest e C P Q R
          (Pointwise.riemannianMeasure (M := M) (I e) mu (b e)) ν'
          a ha scale g N) =
      familySum e mu C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N := by
  change SeparationQuotient.mk
      (WeakW12Classical.toWeakRaw (I e) mu (b e)
        (RobinEnergyW12Approximation.classical (I e) mu (b e) ν'
          (familyTest e C P Q R
            (Pointwise.riemannianMeasure (M := M) (I e) mu (b e)) ν'
            a ha scale g N))) =
    SeparationQuotient.mk
      (familySumWeak e mu C P Q R continuous_const
        (fun _ ↦ zero_lt_one) a ha scale g N)
  rw [familySumWeak_eq_toWeakRaw_familyClassical e mu C P Q R
    continuous_const (fun _ ↦ zero_lt_one) a ha scale g N]
  congr 1
  apply Subtype.ext
  change raw (I e) mu (b e)
      (WeakW12Classical.toWeakRaw (I e) mu (b e)
        (RobinEnergyW12Approximation.classical (I e) mu (b e) ν'
          (familyTest e C P Q R
            (Pointwise.riemannianMeasure (M := M) (I e) mu (b e)) ν'
            a ha scale g N))) =
    raw (I e) mu (b e)
      (WeakW12Classical.toWeakRaw (I e) mu (b e)
        (familyClassical e mu C P Q R continuous_const
          (fun _ ↦ zero_lt_one) a ha scale g N))
  rw [WeakW12Classical.raw_toWeakRaw, WeakW12Classical.raw_toWeakRaw]
  have hfn :
      MS.C1dT.fn (I e) mu (b e) (fun _ : M ↦ 1) 0
        (RobinEnergyW12Approximation.classical (I e) mu (b e) ν'
          (familyTest e C P Q R
            (Pointwise.riemannianMeasure (M := M) (I e) mu (b e)) ν'
            a ha scale g N)) =
      MS.C1dT.fn (I e) mu (b e) (fun _ : M ↦ 1) 0
        (familyClassical e mu C P Q R continuous_const
          (fun _ ↦ zero_lt_one) a ha scale g N) := by
    change finitePoissonScalar e C P Q R a ha scale g N = _
    have hcarrier := congrArg
      (fun u : Carrier (I e) mu (b e) (fun _ : M ↦ 1) 0 ↦
        (raw (I e) mu (b e) u).1)
      (familySumWeak_eq_toWeakRaw_familyClassical e mu C P Q R
        continuous_const (fun _ ↦ zero_lt_one) a ha scale g N)
    rw [WeakW12Classical.raw_toWeakRaw] at hcarrier
    exact (raw_familySumWeak_fn e mu C P Q R continuous_const
      (fun _ ↦ zero_lt_one) a ha scale g N).symm.trans hcarrier
  rw [hfn]

/-- On genuine localized physical data, the fixed plateau does not change
the synthesized circle field. -/
theorem plateauCircleMultiplier_localData
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) (i : Fin r) :
    plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)) =
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) := by
  apply Lp.ext
  let q : M → ℝ := A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  have hread := A.local_reading (by norm_num : (0 : ℝ) ≤ 3 / 2) v q .rfl i
  filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)), hread] with θ hmul hreadθ
  rw [hmul, hreadθ]
  change
    FullChartBoundaryLineLocalization.lineWeight e (P i).modelPoint
        (C.centres (P i).chartIndex) (R.cutoff i) (BoundaryLinePeriodization.parameter scale θ) *
      (FullChartBoundaryLocalizationSystem.weight e C P Q i
          (BoundaryLinePeriodization.parameter scale θ) *
        q (FullChartBoundaryParameter.physicalPoint e (P i).modelPoint
          (C.centres (P i).chartIndex) (BoundaryLinePeriodization.parameter scale θ))) = _
  rw [← mul_assoc, lineWeight_plateau_mul_weight e C P Q R i]

set_option maxHeartbeats 1000000 in
/-- The literal boundary values of the finite intrinsic Poisson collars
converge in the genuine boundary `L²` space to the prescribed physical
`H³⁄²` datum. -/
theorem exists_tendsto_finite_boundary_sum
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) :
    ∃ T : Fin r → BoundaryRealL2.CircleL2 →L[ℝ] BX,
      Tendsto (fun N ↦ ∑ i, T i (plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (poissonTrunc (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N))))
        atTop (𝓝 (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v)) ∧
      ∀ N,
        ((show BX from ∑ i, T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (poissonTrunc (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) :
          M → ℝ) =ᵐ[ν]
            finitePoissonScalar e C P Q R a ha scale
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N := by
  have hwindow (i : Fin r) :
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
          coreBoundary e C (P i) ⊆
        Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp (A.support_margin i t ht)
    have hp := mul_pos A.positive_scale Real.pi_pos
    constructor <;> nlinarith [hm.1, hm.2]
  obtain ⟨T, hT⟩ := exists_returning_family e C metric hboundary P
    A.positive_scale hwindow
  have hν : ∀ᵐ p ∂ν, p ∈ (I e).boundary M := by
    rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
    exact ae_restrict_mem hboundary.measurableSet
  refine ⟨T, ?_, ?_⟩
  · have hcomponent (i : Fin r) :
        Tendsto (fun N ↦ T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (poissonTrunc (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N))))
          atTop (𝓝 (T i (circleSynthesis
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)))) := by
      have h := (T i).continuous.continuousAt.tendsto.comp
        (tendsto_plateauCircleMultiplier_poissonTrunc e C P Q R scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) i)
      rw [plateauCircleMultiplier_localData e C metric hboundary P Q R A v i] at h
      exact h
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hcomponent i)
    have hlimit :
        (∑ i, T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i))) =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
      apply Lp.ext
      have hlocal : ∀ i,
          (T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)) : M → ℝ) =ᵐ[ν]
            fun p ↦ Q.weights i p *
              (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v : M → ℝ) p :=
        fun i ↦ globalCircleReturn_localData_ae_of_order A
          (by norm_num : (0 : ℝ) ≤ 3 / 2) i (T i) (hT i) hν v
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
          T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i))),
        ae_all_iff.mpr hlocal, hν] with p hsumread hlocalread hp
      rw [hsumread]
      simp only [Finset.sum_apply, hlocalread, ← Finset.sum_mul,
        Q.sum_eq_one hp, one_mul]
    rw [hlimit] at hsum
    exact hsum
  · intro N
    have hterm : ∀ i,
        ((show BX from T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (poissonTrunc (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) :
          M → ℝ) =ᵐ[ν]
            surfacePlateauLocalPoisson e C P Q R (ha i) scale
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i := by
      intro i
      have hreturned := hT i _
        (finitePoissonBoundaryLine e C P Q R (ha i) scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i)
        (plateauCircleMultiplier_poissonTrunc_coe_ae e C P Q R
          (ha i) A.positive_scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i)
      filter_upwards [hreturned, hν] with p hreturnedp hp
      exact hreturnedp.trans
        (indicator_finitePoissonBoundaryLine_eq_surface e C P Q R
          (ha i) A.positive_scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v)
          N i (hwindow i) hp)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
        T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (poissonTrunc (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))),
      ae_all_iff.mpr hterm] with p hsumread htermread
    rw [hsumread]
    simp only [finitePoissonScalar, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ htermread i)

set_option maxHeartbeats 10000000 in
/-- Any continuous weak trace that reads every finite intrinsic Poisson
approximant literally must read its `W¹˒²` limit as the prescribed physical
boundary datum. -/
theorem trace_limit_eq_physical
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale)
    (T : WeakW12.Space (I e) mu (b e) rho delta →L[ℝ] BX)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (u : WeakW12.Space (I e) mu (b e) rho delta)
    (hu : Tendsto (familySum e mu C P Q R (delta := delta) hrho hpos
      a ha scale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
      atTop (𝓝 u))
    (htraceRead : ∀ N,
      (T (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N) : M → ℝ)
          =ᵐ[ν] finitePoissonScalar e C P Q R a ha scale
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N) :
    T u = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨S, hboundaryLimit, hboundaryRead⟩ :=
    exists_tendsto_finite_boundary_sum e C metric hboundary P Q R A a ha v
  let Y := fun N ↦ ∑ i, S i (plateauCircleMultiplier e C P Q R scale i
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (poissonTrunc (d i) N)))
  have hseqEq (N : ℕ) :
      T (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N) = Y N := by
    apply Lp.ext
    exact (htraceRead N).trans (hboundaryRead N).symm
  have htraceLimit : Tendsto (fun N ↦
      T (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N)) atTop (𝓝 (T u)) :=
    T.continuous.continuousAt.tendsto.comp hu
  have htraceLimit' : Tendsto Y atTop (𝓝 (T u)) := by
    rw [show Y = fun N ↦ T (familySum e mu C P Q R (delta := delta)
      hrho hpos a ha scale d N) by
        funext N
        exact (hseqEq N).symm]
    exact htraceLimit
  exact tendsto_nhds_unique htraceLimit' hboundaryLimit

set_option maxHeartbeats 10000000 in
/-- A globally compatible weak trace automatically has the finite reading
hypothesis required by `trace_limit_eq_physical`. Thus the returned physical
datum is carried by the same operator that reads every later geometric patch. -/
theorem trace_limit_eq_physical_of_reads
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale)
    (T : WeakW12.Space (I e) mu (b e) rho delta →L[ℝ] BX)
    (hT : RiemannianWeakW12TraceCompatibility.Reads
      e mu C metric hrho hpos hboundary T)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (u : WeakW12.Space (I e) mu (b e) rho delta)
    (hu : Tendsto (familySum e mu C P Q R (delta := delta) hrho hpos
      a ha scale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
      atTop (nhds u)) :
    T u = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
  apply trace_limit_eq_physical e mu C metric hboundary P Q R
    hrho hpos A T a ha v u hu
  intro N
  exact RiemannianWeakW12TraceCompatibility.classical_of_reads
    e mu C metric hrho hpos hboundary T hT
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N)
      (finitePoissonScalar e C P Q R a ha scale
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N)
      (.of_eq (raw_familySumWeak_fn e mu C P Q R hrho hpos a ha scale
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N))
      ((finitePoissonScalar_contMDiff e C P Q R a ha scale
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N).of_le
          (by norm_num))

set_option maxHeartbeats 10000000 in
/-- There is a compact trace which both returns every Poisson limit to its
prescribed physical datum and reads every geometric patch. -/
theorem exists_compatible_trace_returning_limit
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale) :
    ∃ T : WeakW12.Space (I e) mu (b e) rho delta →L[ℝ] BX,
      IsCompactOperator T ∧
      RiemannianWeakW12TraceCompatibility.Reads
        e mu C metric hrho hpos hboundary T ∧
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : WeakW12.Space (I e) mu (b e) rho delta,
            Tendsto (familySum e mu C P Q R (delta := delta) hrho hpos
              a ha scale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (nhds u) ∧
            T u = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
  obtain ⟨T, ⟨hcompact, hreads⟩, _hunique⟩ :=
    RiemannianWeakW12TraceCompatibility.exists_unique_compact_trace
      e mu C metric hrho hpos hboundary (δ := delta)
  obtain ⟨a, ha, hlimits⟩ := exists_limit_familySum
    e mu C P Q R (delta := delta) hrho hpos A.positive_scale
  refine ⟨T, hcompact, hreads, a, ha, fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := hlimits
    (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v)
  exact ⟨u, hu, trace_limit_eq_physical_of_reads
    e mu C metric hboundary P Q R hrho hpos A T hreads a ha v u hu⟩

set_option maxHeartbeats 10000000 in
/-- The intrinsic compact weak trace of the Poisson `W¹˒²` limit is
exactly the prescribed physical `H³⁄²` boundary field. -/
theorem exists_trace_returning_limit
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale) :
    ∃ T : WeakW12.Space (I e) mu (b e) rho delta →L[ℝ] BX,
      IsCompactOperator T ∧
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : WeakW12.Space (I e) mu (b e) rho delta,
            Tendsto (familySum e mu C P Q R (delta := delta) hrho hpos
              a ha scale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            T u = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
  obtain ⟨T, hcompact, hT⟩ := exists_global_compact_trace
    e mu C metric hrho hpos hboundary
  obtain ⟨a, ha, hlimits⟩ := exists_limit_familySum
    e mu C P Q R (delta := delta) hrho hpos A.positive_scale
  refine ⟨T, hcompact, a, ha, fun v ↦ ?_⟩
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨u, hu⟩ := hlimits d
  have htraceRead (N : ℕ) :
      (T (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N) : M → ℝ) =ᵐ[ν]
          finitePoissonScalar e C P Q R a ha scale d N := by
    exact hT
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N)
      (finitePoissonScalar e C P Q R a ha scale d N)
      (.of_eq (raw_familySumWeak_fn e mu C P Q R
        hrho hpos a ha scale d N))
      ((finitePoissonScalar_contMDiff e C P Q R a ha scale d N).of_le
        (by norm_num))
  exact ⟨u, hu, trace_limit_eq_physical e mu C metric hboundary P Q R
    hrho hpos A T a ha v u hu htraceRead⟩

set_option maxHeartbeats 10000000 in
/-- Every physical `H³⁄²` datum has a genuine harmonic Robin-energy lift,
constructed from the intrinsic Poisson collars.  Its boundary is the original
physical field, and the lift is orthogonal to the completed zero-boundary
Dirichlet space. -/
theorem exists_harmonic_poisson_lift
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale) :
    let m := Module.Basis.addHaar (b e)
    let dA := Pointwise.riemannianMeasure (M := M) (I e) m (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) m (b e)
    let _ : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : WeakW12.Space (I e) m (b e) (fun _ : M ↦ 1) 0,
          ∃ w : RobinEnergyCompletion.Space (I e) dA ν,
            Tendsto (fun N ↦ RobinEnergyW12Approximation.weakTest
              (I e) m (b e) ν
              (familyTest e C P Q R dA ν a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N))
              atTop (𝓝 u) ∧
            RobinEnergyCompletion.boundary (I e) dA ν w =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
            RobinHarmonicProjection.correction (I e) dA ν
              (by
                rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
                exact ae_restrict_mem hboundary.measurableSet) w = 0 ∧
            (∀ z : DirichletEnergyCompletion.Space (I e) dA,
              inner ℝ w
                (DirichletToRobinEnergy.inclusion (I e) dA ν
                  (by
                    rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
                    exact ae_restrict_mem hboundary.measurableSet) z) = 0) ∧
            ‖w‖ ≤ B * ‖u‖ := by
  dsimp only
  let m := Module.Basis.addHaar (b e)
  let dA := Pointwise.riemannianMeasure (M := M) (I e) m (b e)
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) m (b e)
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
  obtain ⟨T, _hcompact, B, hB, hT, hlift⟩ :=
    RiemannianRobinHarmonicW12Lift.exists_harmonic_lift
      e C metric hboundary
  obtain ⟨a, ha, hlimits⟩ := exists_limit_familySum
    e m C P Q R (delta := 0) continuous_const
      (fun _ : M ↦ zero_lt_one) A.positive_scale
  refine ⟨B, hB, a, ha, fun v ↦ ?_⟩
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  let t : ℕ → RobinEnergySeminorm.Test (I e) dA ν := fun N ↦
    familyTest e C P Q R dA ν a ha scale d N
  obtain ⟨u, hu⟩ := hlimits d
  have hweak (N : ℕ) :
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d N := by
    exact weakTest_familyTest e m C P Q R ν a ha scale d N
  have hutest : Tendsto (fun N ↦
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N))
      atTop (𝓝 u) := by
    rw [show (fun N ↦ RobinEnergyW12Approximation.weakTest
      (I e) m (b e) ν (t N)) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d by
      funext N
      exact hweak N]
    exact hu
  have htraceRead (N : ℕ) :
      (T (familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d N) : M → ℝ)
          =ᵐ[ν] finitePoissonScalar e C P Q R a ha scale d N := by
    rw [← hweak N]
    rw [hT (t N)]
    exact RobinEnergySeminorm.trace_ae (I e) dA ν (t N)
  have hTu : T u = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v :=
    trace_limit_eq_physical e m C metric hboundary P Q R
      continuous_const (fun _ ↦ zero_lt_one) A T a ha v u hu htraceRead
  obtain ⟨w, hwboundary, hwcorrection, hworthogonal, hwnorm⟩ :=
    hlift t u hutest
  refine ⟨u, w, hutest, ?_, hwcorrection, hworthogonal, hwnorm⟩
  exact hwboundary.trans hTu

end SteklovLean.RiemannianPoissonW12BoundaryReturn

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.raw_familySumWeak_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.raw_familySumWeak_fn

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_tendsto_finite_boundary_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_tendsto_finite_boundary_sum

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.trace_limit_eq_physical_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.trace_limit_eq_physical_of_reads

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_compatible_trace_returning_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_compatible_trace_returning_limit

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_trace_returning_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_trace_returning_limit

/-- info: 'SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_harmonic_poisson_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12BoundaryReturn.exists_harmonic_poisson_lift
