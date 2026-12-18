module

public import SteklovLean.RiemannianWeakW12CompactTrace
public import SteklovLean.RobinEnergyW12Approximation
public import SteklovLean.RobinHarmonicProjection

@[expose] public section

/-! # Intrinsic harmonic Robin-energy lifts of weak W¹,² limits

For an arbitrary smooth Riemannian metric on the compact physical boundary,
the genuine compact weak W¹,² trace controls the Robin energy norm.  Hence any
weak W¹,² element obtained as a limit of compact C² tests has a Robin-energy
lift.  Orthogonal projection away from the completed zero-boundary energy
space makes that lift harmonic while preserving its physical boundary value.

This result uses no immersion.  The remaining input needed for the physical
H³ᐟ² core is a collar construction producing the required weak W¹,² limit.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianRobinHarmonicW12Lift

open FullChartAffineWeakJet BoundaryInteriorAtlas
open RiemannianGlobalBoundaryMeasure RiemannianWeakW12CompactTrace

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
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "m" => Module.Basis.addHaar (halfSpaceBasis e)
local notation "dA" => Pointwise.riemannianMeasure (M := M) I m b
local notation "ν" => boundaryMeasure e C g hboundary

/-- The intrinsic compact weak W¹,² trace and harmonic projection together
produce a physical harmonic Robin-energy lift of every limit of compact C²
tests.  The estimate is uniform in the limiting weak W¹,² element. -/
theorem exists_harmonic_lift :
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I m b
    let _ : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hboundary).1
    ∃ T : WeakW12.Space I m b (fun _ : M ↦ 1) 0 →L[ℝ] Lp ℝ 2 ν,
      IsCompactOperator T ∧
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ t : RobinEnergySeminorm.Test I dA ν,
          T (RobinEnergyW12Approximation.weakTest I m b ν t) =
            RobinEnergySeminorm.trace I dA ν t) ∧
        ∀ (u : ℕ → RobinEnergySeminorm.Test I dA ν)
          (f : WeakW12.Space I m b (fun _ : M ↦ 1) 0),
          Tendsto (fun n ↦ RobinEnergyW12Approximation.weakTest I m b ν (u n))
            atTop (𝓝 f) →
          ∃ w : RobinEnergyCompletion.Space I dA ν,
            RobinEnergyCompletion.boundary I dA ν w = T f ∧
            RobinHarmonicProjection.correction I dA ν
              (by
                rw [← (boundaryMeasure_spec e C g hboundary).2.1]
                exact ae_restrict_mem hboundary.measurableSet) w = 0 ∧
            (∀ z : DirichletEnergyCompletion.Space I dA,
              inner ℝ w
                (DirichletToRobinEnergy.inclusion I dA ν
                  (by
                    rw [← (boundaryMeasure_spec e C g hboundary).2.1]
                    exact ae_restrict_mem hboundary.measurableSet) z) = 0) ∧
            ‖w‖ ≤ B * ‖f‖ := by
  intro instArea instBoundary
  let hν : ∀ᵐ p ∂ν, p ∈ (I).boundary M := by
    rw [← (boundaryMeasure_spec e C g hboundary).2.1]
    exact ae_restrict_mem hboundary.measurableSet
  obtain ⟨T, hcompact, hread⟩ :=
    RiemannianWeakW12CompactTrace.exists_global_compact_trace e m C g
      (rho := fun _ : M ↦ 1) (δ := 0) continuous_const (fun _ ↦ zero_lt_one) hboundary
  have hT (t : RobinEnergySeminorm.Test I dA ν) :
      T (RobinEnergyW12Approximation.weakTest I m b ν t) =
        RobinEnergySeminorm.trace I dA ν t := by
    have hclass := hread
      (WeakW12Classical.toWeakRaw I m b
        (RobinEnergyW12Approximation.classical I m b ν t))
      (RobinEnergySeminorm.fn I dA ν t) Filter.EventuallyEq.rfl
      ((RobinEnergySeminorm.regular I dA ν t).of_le (by norm_num))
    apply Lp.ext
    filter_upwards [hclass, RobinEnergySeminorm.trace_ae I dA ν t] with p hp hq
    exact hp.trans hq.symm
  obtain ⟨B, hB, hlimit⟩ :=
    RobinEnergyW12Approximation.exists_limit I m b ν T hT
  refine ⟨T, hcompact, B, hB, hT, ?_⟩
  intro u f huf
  obtain ⟨w₀, _hw₀, hboundary₀, hnorm₀⟩ := hlimit u f huf
  let w := RobinHarmonicProjection.harmonic I dA ν hν w₀
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact (RobinHarmonicProjection.boundary_harmonic I dA ν hν w₀).trans hboundary₀
  · exact RobinHarmonicProjection.correction_harmonic I dA ν hν w₀
  · intro z
    exact RobinHarmonicProjection.inner_harmonic_inclusion I dA ν hν w₀ z
  · exact (RobinHarmonicProjection.norm_harmonic_le I dA ν hν w₀).trans hnorm₀

end SteklovLean.RiemannianRobinHarmonicW12Lift

/-- info: 'SteklovLean.RiemannianRobinHarmonicW12Lift.exists_harmonic_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinHarmonicW12Lift.exists_harmonic_lift
