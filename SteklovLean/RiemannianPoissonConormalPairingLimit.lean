module

public import SteklovLean.RiemannianPoissonFirstTraceLimit

@[expose] public section

/-! # Passing physical conormal pairings to the Poisson limit

Strong convergence in the canonical boundary `L²(ds_g)` is converted into
convergence of the literal boundary integrals used in Green's identity.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonConormalPairingLimit

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartGlobalBoundaryMeasure
open FullChartAffineWeakJet
open RiemannianPoissonFirstTraceLimit

/-- Strong `L²` convergence passes through the literal real product
integral against every fixed `L²` field. -/
theorem tendsto_integral_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : ℕ → Lp ℝ 2 μ) (u w : Lp ℝ 2 μ)
    (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun N ↦ ∫ x, (f N : α → ℝ) x * (w : α → ℝ) x ∂μ)
      atTop (𝓝 (∫ x, (u : α → ℝ) x * (w : α → ℝ) x ∂μ)) := by
  have hinner : Tendsto (fun N ↦ inner ℝ (f N) w) atTop
      (𝓝 (inner ℝ u w)) := by
    exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp hf
  simpa only [L2.inner_def, Real.inner_apply] using hinner

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch
    ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- The returned finite Poisson conormals converge in their literal physical
Green pairing against every fixed boundary `L²` test. -/
theorem localFirstTrace_pairing_tendsto
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (hboundary : IsCompact ((I e).boundary M))
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2))
    (T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
      RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hboundary)
    (v : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2)
    (hconv : Tendsto (fun N ↦ T (fun i j ↦
      localFirstTrace e C P Q R (ha i) scale g N i j))
        atTop (𝓝 (T v)))
    (w : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hboundary) :
    Tendsto (fun N ↦ ∫ p,
        (T (fun i j ↦ localFirstTrace e C P Q R
          (ha i) scale g N i j) : M → ℝ) p * (w : M → ℝ) p
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hboundary)
      atTop (𝓝 (∫ p, (T v : M → ℝ) p * (w : M → ℝ) p
        ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C metric hboundary)) := by
  exact tendsto_integral_mul
    (fun N ↦ T (fun i j ↦ localFirstTrace e C P Q R
      (ha i) scale g N i j)) (T v) w hconv

/-- The joint same-collar completion package already includes convergence of
all literal physical boundary pairings. -/
theorem exists_joint_completion_physicalConormal_pairingLimit
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (hboundary : IsCompact ((I e).boundary M))
    (hE : Module.finrank ℝ E = 2)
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
      ∀ g : FiniteCircleSobolevSynthesis.Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e))),
        ∃ T : (Fin r → Fin 2 → BoundaryLinePeriodization.LineL2) →L[ℝ]
            RiemannianGlobalBoundaryMeasure.BoundaryL2
              e C metric hboundary,
        ∃ v : Fin r → Fin 2 → BoundaryLinePeriodization.LineL2,
          Tendsto (RiemannianPoissonFiniteFamilyEstimate.familyCompletion
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE continuous_const
              (fun _ ↦ zero_lt_one) P Q R a ha scale g)
            atTop (nhds u) ∧
          Tendsto (fun N ↦ T (fun i j ↦
            localFirstTrace e C P Q R (ha i) scale g N i j))
              atTop (nhds (T v)) ∧
          (T v : M → ℝ) =ᵐ[
              RiemannianGlobalBoundaryMeasure.boundaryMeasure
                e C metric hboundary]
            (fun p ↦ ∑ i,
              (FullChartGlobalBoundaryMeasure.coreBoundary e C (P i)).indicator
                (fun x ↦ ∑ j,
                  RiemannianChartConormal.conormalCoeff
                    (I e) (b e) (C.centres (P i).chartIndex) j x *
                  (v i j : ℝ → ℝ)
                    (FullChartBoundaryTransition.boundaryCoordinate
                      e (P i).modelPoint
                      (C.centres (P i).chartIndex) x)) p) ∧
          ∀ w : RiemannianGlobalBoundaryMeasure.BoundaryL2
              e C metric hboundary,
            Tendsto (fun N ↦ ∫ p,
                (T (fun i j ↦ localFirstTrace e C P Q R
                  (ha i) scale g N i j) : M → ℝ) p * (w : M → ℝ) p
                ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure
                  e C metric hboundary)
              atTop (𝓝 (∫ p, (T v : M → ℝ) p * (w : M → ℝ) p
                ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure
                  e C metric hboundary)) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨a, ha, H⟩ :=
    RiemannianPoissonFirstTraceLimit.exists_joint_completion_physicalConormalLimit
      e C P Q R metric hboundary hE hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  obtain ⟨u, T, v, hu, hn, _hreturn, hrep⟩ := H g
  refine ⟨u, T, v, hu, hn, hrep, ?_⟩
  intro w
  exact localFirstTrace_pairing_tendsto
    e C P Q R metric hboundary a ha scale g T v hn w

end SteklovLean.RiemannianPoissonConormalPairingLimit

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonConormalPairingLimit.tendsto_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalPairingLimit.tendsto_integral_mul

/-- info: 'SteklovLean.RiemannianPoissonConormalPairingLimit.localFirstTrace_pairing_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalPairingLimit.localFirstTrace_pairing_tendsto

/-- info: 'SteklovLean.RiemannianPoissonConormalPairingLimit.exists_joint_completion_physicalConormal_pairingLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalPairingLimit.exists_joint_completion_physicalConormal_pairingLimit
