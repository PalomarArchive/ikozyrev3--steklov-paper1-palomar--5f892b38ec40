module

public import SteklovLean.RiemannianPoissonW22W12Bridge
public import SteklovLean.RiemannianPoissonW12BoundaryReturn
public import SteklovLean.RiemannianCompatiblePhysicalLaplacian

@[expose] public section

/-! # Physical boundary return of the intrinsic Poisson W22 limit

The intrinsic second-order completion limit has a canonical first-order
reading.  This file transfers the genuine compact physical trace theorem to
that reading and proves that it returns the prescribed boundary datum.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW22BoundaryReturn

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartPoissonFiniteTrace
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open RiemannianPoissonW12BoundaryReturn
open RiemannianPoissonW22W12Bridge RiemannianPoissonFiniteFamilyEstimate
open RiemannianWeakW12CompactTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev BX := BoundaryL2 e C metric hboundary
abbrev W22 := UniformSpace.Completion
  (RiemannianCompatibleWeakW22.CompatibleWeakW22
    (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))

set_option maxHeartbeats 10000000 in
/-- A single compact physical trace reads the canonical W12 image of every
intrinsic Poisson W22 limit as the prescribed physical boundary datum.  The
two convergence statements refer to exactly the same finite approximants. -/
theorem exists_trace_returning_limit
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale) :
    ∃ T : WeakW12.Space (I e) mu (b e) rho delta →L[ℝ] BX e C metric hboundary,
      IsCompactOperator T ∧
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : W22 e mu C rho delta hE,
            Tendsto
              (familyCompletion e mu C rho delta hE hrho hpos P Q R
                a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto
              (familySum e mu C P Q R (delta := delta) hrho hpos
                a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop
              (𝓝 (RiemannianCompatibleWeakToW12.toWeak
                (I e) mu (b e) C rho delta hE hrho hpos u)) ∧
            T (RiemannianCompatibleWeakToW12.toWeak
              (I e) mu (b e) C rho delta hE hrho hpos u) =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
  obtain ⟨T, hcompact, hT⟩ := exists_global_compact_trace
    e mu C metric hrho hpos hboundary
  obtain ⟨a, ha, hlimits⟩ := exists_identified_limits
    e mu C rho delta hE hrho hpos P Q R A.positive_scale
  refine ⟨T, hcompact, a, ha, fun v ↦ ?_⟩
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨u, hu2, hu1⟩ := hlimits d
  have htraceRead (N : ℕ) :
      (T (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N) : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
          finitePoissonScalar e C P Q R a ha scale d N := by
    exact hT
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale d N)
      (finitePoissonScalar e C P Q R a ha scale d N)
      (.of_eq (raw_familySumWeak_fn e mu C P Q R
        hrho hpos a ha scale d N))
      ((finitePoissonScalar_contMDiff e C P Q R a ha scale d N).of_le
        (by norm_num))
  refine ⟨u, hu2, hu1, ?_⟩
  exact trace_limit_eq_physical e mu C metric hboundary P Q R
    hrho hpos A T a ha v _ hu1 htraceRead

set_option maxHeartbeats 10000000 in
/-- A fixed intrinsic `W²,²` Poisson limit determines a Robin-energy limit
from the very same collar widths and finite Poisson family.  This is the
fixed-family form needed when the limiting conormal has already been chosen
simultaneously with the `W²,²` limit. -/
theorem exists_harmonic_poisson_lift_of_tendsto
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
      atTop (𝓝 u)) :
    let m := Module.Basis.addHaar (b e)
    let dA := Pointwise.riemannianMeasure (M := M) (I e) m (b e)
    let ν := boundaryMeasure e C metric hboundary
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) m (b e)
    let _ : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
    ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ν,
      Tendsto
        (familySum e m C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
        atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
          (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u)) ∧
      Tendsto (fun N ↦
        (familyTest e C P Q R dA ν a ha scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
            RobinEnergyCompletion.Space (I e) dA ν))
        atTop (𝓝 w₀) ∧
      w = RobinHarmonicProjection.harmonic (I e) dA ν
        (by
          change ∀ᵐ p ∂boundaryMeasure e C metric hboundary,
            p ∈ (I e).boundary M
          rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
          exact ae_restrict_mem hboundary.measurableSet) w₀ ∧
      RobinEnergyCompletion.boundary (I e) dA ν w =
        A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
      RobinHarmonicProjection.correction (I e) dA ν
        (by
          change ∀ᵐ p ∂boundaryMeasure e C metric hboundary,
            p ∈ (I e).boundary M
          rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
          exact ae_restrict_mem hboundary.measurableSet) w = 0 := by
  dsimp only
  let m := Module.Basis.addHaar (b e)
  let dA := Pointwise.riemannianMeasure (M := M) (I e) m (b e)
  let ν := boundaryMeasure e C metric hboundary
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) m (b e)
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
  obtain ⟨T, _hcompact, _B, _hB, hT, _hlift⟩ :=
    RiemannianRobinHarmonicW12Lift.exists_harmonic_lift
      e C metric hboundary
  obtain ⟨_B', _hB', hlimit⟩ :=
    RobinEnergyW12Approximation.exists_limit (I e) m (b e) ν T hT
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  let t : ℕ → RobinEnergySeminorm.Test (I e) dA ν := fun N ↦
    familyTest e C P Q R dA ν a ha scale d N
  have hu1 : Tendsto
      (familySum e m C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d)
      atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
        (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)) := by
    have hmap := (RiemannianCompatibleWeakToW12.toWeak
      (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)).continuous.continuousAt.tendsto.comp hu
    apply hmap.congr'
    filter_upwards with N
    simpa only [Function.comp_apply, m, d] using
      (RiemannianPoissonW22W12Bridge.toWeak_familyCompletion
        e (b e).addHaar C (fun _ : M ↦ 1) 0 hE continuous_const
          (fun _ ↦ zero_lt_one) P Q R a ha scale
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N)
  have hweak (N : ℕ) :
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d N := by
    exact weakTest_familyTest e m C P Q R ν a ha scale d N
  have hutest : Tendsto (fun N ↦
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N))
      atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
        (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)) := by
    rw [show (fun N ↦ RobinEnergyW12Approximation.weakTest
      (I e) m (b e) ν (t N)) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d by
      funext N
      exact hweak N]
    exact hu1
  have htraceRead (N : ℕ) :
      (T (familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d N) : M → ℝ)
          =ᵐ[ν] finitePoissonScalar e C P Q R a ha scale d N := by
    rw [← hweak N]
    rw [hT (t N)]
    exact RobinEnergySeminorm.trace_ae (I e) dA ν (t N)
  have hTu : T (RiemannianCompatibleWeakToW12.toWeak
      (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u) =
      A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v :=
    trace_limit_eq_physical e m C metric hboundary P Q R
      continuous_const (fun _ ↦ zero_lt_one) A T a ha v _ hu1 htraceRead
  obtain ⟨w₀, hw₀, hw₀boundary, _hw₀norm⟩ := hlimit t _ hutest
  let hν : ∀ᵐ p ∂ν, p ∈ (I e).boundary M := by
    change ∀ᵐ p ∂boundaryMeasure e C metric hboundary,
      p ∈ (I e).boundary M
    rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
    exact ae_restrict_mem hboundary.measurableSet
  let w := RobinHarmonicProjection.harmonic (I e) dA ν hν w₀
  refine ⟨w₀, w, hu1, hw₀, rfl, ?_, ?_⟩
  · exact (RobinHarmonicProjection.boundary_harmonic
      (I e) dA ν hν w₀).trans (hw₀boundary.trans hTu)
  · exact RobinHarmonicProjection.correction_harmonic
      (I e) dA ν hν w₀

set_option maxHeartbeats 200000 in
/-- The harmonic Robin lift can be chosen from the canonical W12 image of an
actual intrinsic W22 Poisson limit.  Its boundary is the original physical
field, it is orthogonal to the completed zero-boundary Dirichlet space, and
its norm is controlled by that canonical first-order image. -/
theorem exists_harmonic_poisson_lift
    {scale : ℝ}
    (A : RiemannianPhysicalSobolevSpace.Localization
      e C metric hboundary P Q scale) :
    let m := Module.Basis.addHaar (b e)
    let dA := Pointwise.riemannianMeasure (M := M) (I e) m (b e)
    let ν := boundaryMeasure e C metric hboundary
    let hdA : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) m (b e)
    let hνfin : IsFiniteMeasure ν := (boundaryMeasure_spec e C metric hboundary).1
    let hν : ∀ᵐ p ∂ν, p ∈ (I e).boundary M := by
      change ∀ᵐ p ∂boundaryMeasure e C metric hboundary, p ∈ (I e).boundary M
      rw [← (boundaryMeasure_spec e C metric hboundary).2.1]
      exact ae_restrict_mem hboundary.measurableSet
    let lap := RiemannianCompatiblePhysicalLaplacian.physicalLaplacian
      (I e) m (b e) hE (C.fullAtlas (I e))
    let weak := RiemannianCompatibleWeakToW12.toWeak
      (I e) m (b e) C (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
          let family := familyCompletion e m C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale d
          let t : ℕ → RobinEnergySeminorm.Test (I e) dA ν :=
            familyTest e C P Q R dA ν a ha scale d
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) m (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))),
          ∃ w₀ : RobinEnergyCompletion.Space (I e) dA ν,
          ∃ w : RobinEnergyCompletion.Space (I e) dA ν,
            Tendsto family atTop (𝓝 u) ∧
            Tendsto (lap ∘ family) atTop (𝓝 (lap u)) ∧
            Tendsto (fun N ↦ (t N : RobinEnergyCompletion.Space (I e) dA ν))
              atTop (𝓝 w₀) ∧
            Tendsto (fun N ↦ RobinEnergyW12Approximation.weakTest
              (I e) m (b e) ν (t N)) atTop (𝓝 (weak u)) ∧
            w = RobinHarmonicProjection.harmonic (I e) dA ν hν w₀ ∧
            RobinEnergyCompletion.boundary (I e) dA ν w =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
            RobinHarmonicProjection.correction (I e) dA ν hν w = 0 ∧
            (∀ z : DirichletEnergyCompletion.Space (I e) dA,
              inner ℝ w (DirichletToRobinEnergy.inclusion (I e) dA ν hν z) = 0) ∧
            ‖w‖ ≤ B * ‖weak u‖ := by
  intro m dA ν hdA hνfin hν lap weak
  letI : IsFiniteMeasureOnCompacts dA := hdA
  letI : IsFiniteMeasure ν := hνfin
  obtain ⟨T, _hcompact, _B, _hB, hT, _hlift⟩ :=
    RiemannianRobinHarmonicW12Lift.exists_harmonic_lift
      e C metric hboundary
  obtain ⟨B, hB, hlimit⟩ :=
    RobinEnergyW12Approximation.exists_limit (I e) m (b e) ν T hT
  obtain ⟨a, ha, hlimits⟩ := exists_identified_limits
    e m C (fun _ : M ↦ 1) 0 hE continuous_const
      (fun _ : M ↦ zero_lt_one) P Q R A.positive_scale
  refine ⟨B, hB, a, ha, ?_⟩
  intro v d family t
  refine Exists.elim (hlimits d) ?_
  intro u hu
  have hu2 := hu.1
  have hu1 := hu.2
  have hweak (N : ℕ) :
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d N := by
    exact weakTest_familyTest e m C P Q R ν a ha scale d N
  have hutest : Tendsto (fun N ↦
      RobinEnergyW12Approximation.weakTest (I e) m (b e) ν (t N))
      atTop
      (𝓝 (RiemannianCompatibleWeakToW12.toWeak
        (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)) := by
    rw [show (fun N ↦ RobinEnergyW12Approximation.weakTest
      (I e) m (b e) ν (t N)) =
        familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d by
      funext N
      exact hweak N]
    exact hu1
  have htraceRead (N : ℕ) :
      (T (familySum e m C P Q R (rho := fun _ : M ↦ 1) (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d N) : M → ℝ)
          =ᵐ[ν] finitePoissonScalar e C P Q R a ha scale d N := by
    rw [← hweak N]
    rw [hT (t N)]
    exact RobinEnergySeminorm.trace_ae (I e) dA ν (t N)
  have hTu : T (RiemannianCompatibleWeakToW12.toWeak
      (I e) m (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) u) =
      A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v :=
    trace_limit_eq_physical e m C metric hboundary P Q R
      continuous_const (fun _ ↦ zero_lt_one) A T a ha v _ hu1 htraceRead
  refine Exists.elim (hlimit t _ hutest) ?_
  intro w₀ hw₀data
  have hw₀ := hw₀data.1
  have hw₀boundary := hw₀data.2.1
  have hw₀norm := hw₀data.2.2
  let w := RobinHarmonicProjection.harmonic (I e) dA ν hν w₀
  have hlap : Tendsto (lap ∘ family) atTop (𝓝 (lap u)) :=
    (lap.continuous.tendsto u).comp hu2
  refine ⟨u, w₀, w, hu2, hlap, hw₀, hutest, rfl, ?_, ?_, ?_, ?_⟩
  · exact (RobinHarmonicProjection.boundary_harmonic
      (I e) dA ν hν w₀).trans (hw₀boundary.trans hTu)
  · exact RobinHarmonicProjection.correction_harmonic
      (I e) dA ν hν w₀
  · intro z
    exact RobinHarmonicProjection.inner_harmonic_inclusion
      (I e) dA ν hν w₀ z
  · exact (RobinHarmonicProjection.norm_harmonic_le
      (I e) dA ν hν w₀).trans hw₀norm

end SteklovLean.RiemannianPoissonW22BoundaryReturn

/-- info: 'SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_trace_returning_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_trace_returning_limit

/-- info: 'SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift_of_tendsto

/-- info: 'SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift
