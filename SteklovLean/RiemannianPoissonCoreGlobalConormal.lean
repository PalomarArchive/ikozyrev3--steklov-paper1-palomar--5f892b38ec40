module

public import SteklovLean.RiemannianPoissonLimitGlobalGreen
public import SteklovLean.RiemannianPoissonW22BoundaryReturn
public import SteklovLean.RiemannianPoissonFirstTraceLimit

@[expose] public section

/-! # Global correction conormal on the physical H3/2 core

This file joins the intrinsic Poisson construction to the global Green
theorem.  For every physical H3/2 boundary field, the same finite Poisson
family now produces both a harmonic Robin lift with the prescribed boundary
and a regular zero-boundary correction carrying its global physical L2
conormal.  The W22 and Robin limits are no longer caller-supplied inputs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonCoreGlobalConormal

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace
open RiemannianPoissonFiniteFamilyEstimate RiemannianPoissonW12Estimate
open RiemannianPoissonW12BoundaryReturn
open FullChartBoundaryFinitePeetreAssembly
open RiemannianPoissonFirstTraceLimit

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

/-- Every physical H3/2 field has a harmonic Poisson lift whose associated
zero-boundary correction possesses a regular weak-W22 representative, a
global physical L2 conormal, and the exact global Green identity. -/
theorem exists_harmonic_lift_with_correction_global_conormal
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
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale),
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e))),
          ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
            Tendsto
              (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto (fun N ↦
              (familyTest e C P Q R dA ds a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
                  RobinEnergyCompletion.Space (I e) dA ds))
              atTop (𝓝 w₀) ∧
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
            let native := MS.mu0 (M := M) (I e) (m e) (b e)
              (fun _ : M ↦ 1) (0 + 2)
            let lap := RiemannianCompatibleWeakW22.laplacian
              (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) u
            let rho : M → ℝ := fun p ↦
              -((show Lp ℝ 2 native from lap) : M → ℝ) p
            RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal
              e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
              (by
                change ∀ᵐ p ∂boundaryMeasure e C metric hb,
                  p ∈ (I e).boundary M
                rw [← (boundaryMeasure_spec e C metric hb).2.1]
                exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A
  obtain ⟨_B, _hB, a, ha, hall⟩ :=
    RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift
      e C metric hb hE P Q R A
  refine ⟨a, ha, fun v ↦ ?_⟩
  obtain ⟨u, w₀, w, hu, _hlap, hw, hweak, hwdef, hboundary,
    hcorrection, _horthogonal, _hnorm⟩ := hall v
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  have hv : Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d)
      atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
        (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)) := by
    rw [← show (fun N ↦ RobinEnergyW12Approximation.weakTest
      (I e) (m e) (b e) ds
      (familyTest e C P Q R dA ds a ha scale d N)) =
        familySum e (m e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d by
      funext N
      exact weakTest_familyTest e (m e) C P Q R ds a ha scale d N]
    exact hweak
  have hc :=
    RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal
      e metric C hb hcomponent hM P Q R hE a ha scale d u w₀ hu hv hw
  refine ⟨u, w₀, w, hu, hw, hwdef, hboundary, hcorrection, ?_⟩
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier _ _ w₀
  simpa only [RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal] using hc


/-- At a fixed boundary chart point, every physical H3/2 field has a
harmonic Poisson lift whose correction keeps one radius selected before the
plateau family, together with its global physical conormal. -/
theorem exists_harmonic_lift_with_correction_global_conormal_at_fixed_boundary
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
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale),
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e))),
          ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
            Tendsto
              (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto (fun N ↦
              (familyTest e C P Q R dA ds a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
                  RobinEnergyCompletion.Space (I e) dA ds))
              atTop (𝓝 w₀) ∧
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
            let native := MS.mu0 (M := M) (I e) (m e) (b e)
              (fun _ : M ↦ 1) (0 + 2)
            let lap := RiemannianCompatibleWeakW22.laplacian
              (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) u
            let rho : M → ℝ := fun p ↦
              -((show Lp ℝ 2 native from lap) : M → ℝ) p
            RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt
              e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
              chart z0 radius
              (by
                change ∀ᵐ p ∂boundaryMeasure e C metric hb,
                  p ∈ (I e).boundary M
                rw [← (boundaryMeasure_spec e C metric hb).2.1]
                exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  obtain ⟨radius, hradius, hlimit⟩ :=
    RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A
  obtain ⟨_B, _hB, a, ha, hall⟩ :=
    RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift
      e C metric hb hE P Q R A
  refine ⟨a, ha, fun v ↦ ?_⟩
  obtain ⟨u, w₀, w, hu, _hlap, hw, hweak, hwdef, hboundary,
    hcorrection, _horthogonal, _hnorm⟩ := hall v
  let d := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  have hv : Tendsto
      (familySum e (m e) C P Q R (delta := 0)
        continuous_const (fun _ ↦ zero_lt_one) a ha scale d)
      atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
        (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u)) := by
    rw [← show (fun N ↦ RobinEnergyW12Approximation.weakTest
      (I e) (m e) (b e) ds
      (familyTest e C P Q R dA ds a ha scale d N)) =
        familySum e (m e) C P Q R (delta := 0)
          continuous_const (fun _ ↦ zero_lt_one) a ha scale d by
      funext N
      exact weakTest_familyTest e (m e) C P Q R ds a ha scale d N]
    exact hweak
  have hc := hlimit P Q R hE a ha scale d u w₀ hu hv hw
  refine ⟨u, w₀, w, hu, hw, hwdef, hboundary, hcorrection, ?_⟩
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier _ chart z0 radius _ w₀
  simpa only [RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt] using hc

/-- The harmonic lift, the Poisson conormal, and the correction conormal can
all be chosen from one literal collar family.  This is the compatibility
package needed before the two Green identities can be subtracted. -/
theorem exists_same_family_harmonic_lift_with_conormals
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
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale),
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e))),
          ∃ T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
              BoundaryL2 e C metric hb,
          ∃ q : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
          ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
            Tendsto
              (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto
              (familySum e (m e) C P Q R (delta := 0)
                continuous_const (fun _ ↦ zero_lt_one) a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
                (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
                  continuous_const (fun _ ↦ zero_lt_one) u)) ∧
            Tendsto (fun N ↦ T (fun i j ↦
              localFirstTrace e C P Q R (ha i) scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i j))
              atTop (𝓝 (T q)) ∧
            (∀ z : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
              (T z : M → ℝ) =ᵐ[ds]
                conormalFamilyReading e C P metric z) ∧
            Tendsto (fun N ↦
              (familyTest e C P Q R dA ds a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
                  RobinEnergyCompletion.Space (I e) dA ds))
              atTop (𝓝 w₀) ∧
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
            let native := MS.mu0 (M := M) (I e) (m e) (b e)
              (fun _ : M ↦ 1) (0 + 2)
            let lap := RiemannianCompatibleWeakW22.laplacian
              (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) u
            let rho : M → ℝ := fun p ↦
              -((show Lp ℝ 2 native from lap) : M → ℝ) p
            RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal
              e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
              (by
                change ∀ᵐ p ∂boundaryMeasure e C metric hb,
                  p ∈ (I e).boundary M
                rw [← (boundaryMeasure_spec e C metric hb).2.1]
                exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A
  obtain ⟨a, ha, hall⟩ :=
    exists_joint_completion_physicalConormalLimit
      e C P Q R metric hb hE A.positive_scale
  refine ⟨a, ha, fun v ↦ ?_⟩
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨u, T, q, hu, hn, hT, _hq⟩ := hall g
  obtain ⟨w₀, w, hv, hw, hwdef, hboundary, hcorrection⟩ :=
    RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift_of_tendsto
      e C metric hb hE P Q R A a ha v u hu
  have hc :=
    RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal
      e metric C hb hcomponent hM P Q R hE a ha scale g u w₀ hu hv hw
  refine ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, ?_⟩
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier _ _ w₀
  simpa only [RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormal] using hc


/-- The harmonic lift and both conormals come from one collar family while
the correction keeps a radius selected before the plateau and boundary data.
This is the exact-radius compatibility package for harmonic subtraction. -/
theorem exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary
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
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale),
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e))),
          ∃ T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
              BoundaryL2 e C metric hb,
          ∃ q : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
          ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
            Tendsto
              (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto
              (familySum e (m e) C P Q R (delta := 0)
                continuous_const (fun _ ↦ zero_lt_one) a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
                (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
                  continuous_const (fun _ ↦ zero_lt_one) u)) ∧
            Tendsto (fun N ↦ T (fun i j ↦
              localFirstTrace e C P Q R (ha i) scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i j))
              atTop (𝓝 (T q)) ∧
            (∀ z : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
              (T z : M → ℝ) =ᵐ[ds]
                conormalFamilyReading e C P metric z) ∧
            Tendsto (fun N ↦
              (familyTest e C P Q R dA ds a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
                  RobinEnergyCompletion.Space (I e) dA ds))
              atTop (𝓝 w₀) ∧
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
            let native := MS.mu0 (M := M) (I e) (m e) (b e)
              (fun _ : M ↦ 1) (0 + 2)
            let lap := RiemannianCompatibleWeakW22.laplacian
              (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) u
            let rho : M → ℝ := fun p ↦
              -((show Lp ℝ 2 native from lap) : M → ℝ) p
            RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt
              e dA ds C (finiteBoundaryCompactRegion e C P).carrier rho
              chart z0 radius
              (by
                change ∀ᵐ p ∂boundaryMeasure e C metric hb,
                  p ∈ (I e).boundary M
                rw [← (boundaryMeasure_spec e C metric hb).2.1]
                exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  obtain ⟨radius, hradius, hlimit⟩ :=
    RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A
  obtain ⟨a, ha, hall⟩ :=
    exists_joint_completion_physicalConormalLimit
      e C P Q R metric hb hE A.positive_scale
  refine ⟨a, ha, fun v ↦ ?_⟩
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨u, T, q, hu, hn, hT, _hq⟩ := hall g
  obtain ⟨w₀, w, hv, hw, hwdef, hboundary, hcorrection⟩ :=
    RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift_of_tendsto
      e C metric hb hE P Q R A a ha v u hu
  have hc := hlimit P Q R hE a ha scale g u w₀ hu hv hw
  refine ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, ?_⟩
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt
    e dA ds C (finiteBoundaryCompactRegion e C P).carrier _ chart z0 radius _ w₀
  simpa only [RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAt] using hc


/-- A finite family of boundary charts shares one harmonic collar lift and
both conormals, with all radii selected before the plateau and boundary data. -/
theorem exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary_family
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
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale),
      ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
        ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ∃ u : UniformSpace.Completion
              (RiemannianCompatibleWeakW22.CompatibleWeakW22
                (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e))),
          ∃ T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
              BoundaryL2 e C metric hb,
          ∃ q : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
          ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
            Tendsto
              (familyCompletion e (m e) C (fun _ : M ↦ 1) 0 hE
                continuous_const (fun _ ↦ zero_lt_one) P Q R a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 u) ∧
            Tendsto
              (familySum e (m e) C P Q R (delta := 0)
                continuous_const (fun _ ↦ zero_lt_one) a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v))
              atTop (𝓝 (RiemannianCompatibleWeakToW12.toWeak
                (I e) (m e) (b e) C (fun _ : M ↦ 1) 0 hE
                  continuous_const (fun _ ↦ zero_lt_one) u)) ∧
            Tendsto (fun N ↦ T (fun i j ↦
              localFirstTrace e C P Q R (ha i) scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i j))
              atTop (𝓝 (T q)) ∧
            (∀ z : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
              (T z : M → ℝ) =ᵐ[ds]
                conormalFamilyReading e C P metric z) ∧
            Tendsto (fun N ↦
              (familyTest e C P Q R dA ds a ha scale
                (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N :
                  RobinEnergyCompletion.Space (I e) dA ds))
              atTop (𝓝 w₀) ∧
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
            let native := MS.mu0 (M := M) (I e) (m e) (b e)
              (fun _ : M ↦ 1) (0 + 2)
            let lap := RiemannianCompatibleWeakW22.laplacian
              (I e) (m e) (b e) (fun _ : M ↦ 1) 0 hE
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
                exact ae_restrict_mem hb.measurableSet) w₀ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  obtain ⟨radius, hradius, hlimit⟩ :=
    RiemannianPoissonLimitGlobalGreen.exists_correction_global_conormal_at_fixed_boundary_family
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A
  obtain ⟨a, ha, hall⟩ :=
    exists_joint_completion_physicalConormalLimit
      e C P Q R metric hb hE A.positive_scale
  refine ⟨a, ha, fun v ↦ ?_⟩
  let g := A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  obtain ⟨u, T, q, hu, hn, hT, _hq⟩ := hall g
  obtain ⟨w₀, w, hv, hw, hwdef, hboundary, hcorrection⟩ :=
    RiemannianPoissonW22BoundaryReturn.exists_harmonic_poisson_lift_of_tendsto
      e C metric hb hE P Q R A a ha v u hu
  have hc := hlimit P Q R hE a ha scale g u w₀ hu hv hw
  refine ⟨u, T, q, w₀, w, hu, hv, hn, hT, hw, hwdef, hboundary,
    hcorrection, ?_⟩
  change RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily
    e metric dA ds C (finiteBoundaryCompactRegion e C P).carrier _
      chart z0 radius _ w₀
  simpa only [RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily] using hc

end SteklovLean.RiemannianPoissonCoreGlobalConormal

/-- info: 'SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_harmonic_lift_with_correction_global_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_harmonic_lift_with_correction_global_conormal

/-- info: 'SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals

/-- info: 'SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_harmonic_lift_with_correction_global_conormal_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_harmonic_lift_with_correction_global_conormal_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCoreGlobalConormal.exists_same_family_harmonic_lift_with_conormals_at_fixed_boundary_family
