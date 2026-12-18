module

public import SteklovLean.WeakC1CutoffOperator
public import SteklovLean.WeakW12TraceCompatibility
public import SteklovLean.Paper1WeakDensity

@[expose] public section

/-! # Compact C1 cutoffs preserve the full physical boundary trace
A cutoff equal to one almost everywhere for the original boundary measure
preserves the canonical trace of every weak input. First-order density is
constructed from properness and the actual weight growth in the final theorem.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakC1BoundaryCutoff
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartGlobalBoundaryMeasure
open ImmersionCoordinates ImmersionPullbackMetric WeakW12Carrier WeakW12Classical

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "ν" => boundaryMeasure e C F hboundary

section Metric
variable [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- Continuity and the original classical boundary readings give preservation
on the entire weak space, once first-order smooth approximation is available. -/
theorem trace_cutoff_of_smooth_approx
    (happrox : Paper1WeakDensity.HasSmoothApprox e μ rho δ)
    (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary)
    (hT : WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) (hχc : HasCompactSupport χ)
    (hb : χ =ᵐ[ν] (fun _ ↦ 1)) (v : Carrier I μ b rho δ) :
    T (SeparationQuotient.mk (WeakW12C1Cutoff.cutoffRaw I μ b hχ hχc hrho hpos v)) =
      T (SeparationQuotient.mk v) := by
  obtain ⟨s, hs, hlim⟩ := happrox v
  let A := WeakC1CutoffOperator.cutoffRawCLM I μ b (δ := δ) hχ hχc hrho hpos
  let Q := SeparationQuotient.mkCLM ℝ (Carrier I μ b rho δ)
  have ht : Tendsto (fun n ↦ toWeakRaw I μ b (s n)) atTop (𝓝 v) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  have hleft := (((T.comp Q).comp A).continuous.tendsto v).comp ht
  have hright := ((T.comp Q).continuous.tendsto v).comp ht
  have he (n : ℕ) : T (Q (A (toWeakRaw I μ b (s n)))) = T (Q (toWeakRaw I μ b (s n))) := by
    let f := MS.C1dT.fn I μ b rho δ (s n)
    have hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f := (hs n).1.of_le (by simp)
    have hcut := WeakW12TraceCompatibility.classical_of_reads e μ C F hrho hpos hboundary
      T hT (A (toWeakRaw I μ b (s n))) (fun p ↦ χ p * f p)
      (Filter.EventuallyEq.rfl) (hχ.mul hf)
    have horig := WeakW12TraceCompatibility.classical_of_reads e μ C F hrho hpos hboundary
      T hT (toWeakRaw I μ b (s n)) f (Filter.EventuallyEq.rfl) hf
    apply Lp.ext
    filter_upwards [hcut, horig, hb] with p hp hq hbp
    exact hp.trans ((congrArg (fun a : ℝ ↦ a * f p) hbp).trans ((one_mul _).trans hq.symm))
  exact tendsto_nhds_unique hleft (hright.congr (fun n ↦ (he n).symm))

end Metric

/-- On the actual induced geometry, properness and the original weight bound
supply all density needed to preserve the physical trace of every weak input. -/
theorem induced_trace_cutoff (hproper : IsProperMap F.toFun) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p, rho p ≤ B * (1 + ‖F.toFun p‖)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T →
      ∀ {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) (hχc : HasCompactSupport χ),
        χ =ᵐ[ν] (fun _ ↦ 1) → ∀ v : Carrier I μ b rho δ,
          T (SeparationQuotient.mk (WeakW12C1Cutoff.cutoffRaw I μ b hχ hχc hrho hpos v)) =
            T (SeparationQuotient.mk v) := by
  intro g instMetric instContinuous T hT χ hχ hχc hb v
  exact trace_cutoff_of_smooth_approx e μ C F hrho hpos hboundary
    (Paper1WeakDensity.induced_smooth_approx e μ rho δ F hrho hpos hproper hB hbound)
    T hT hχ hχc hb v

end SteklovLean.WeakC1BoundaryCutoff

/-- info: 'SteklovLean.WeakC1BoundaryCutoff.trace_cutoff_of_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1BoundaryCutoff.trace_cutoff_of_smooth_approx

/-- info: 'SteklovLean.WeakC1BoundaryCutoff.induced_trace_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1BoundaryCutoff.induced_trace_cutoff
