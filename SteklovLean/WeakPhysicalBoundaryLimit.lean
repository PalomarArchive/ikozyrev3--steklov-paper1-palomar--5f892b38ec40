module

public import SteklovLean.WeakW12ClassicalTrace

@[expose] public section

/-! # The physical boundary pairing under weak test approximation

The original bounded trace and its literal classical reading suffice for the
boundary limit. No convergence of pointwise boundary representatives is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakPhysicalBoundaryLimit
open ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet FullChartGlobalBoundaryMeasure
open WeakW12Carrier WeakW12Classical WeakW12ClassicalTrace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "ν" => boundaryMeasure e C F hboundary

/-- The actual boundary product is integrable and is the limit of the
classical products for any sequence converging in the original weak norm. -/
theorem integrable_and_limit
    (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary)
    (hT : ClassicalReading e μ C F hboundary T) (g : BoundaryL2 e C F hboundary)
    (v : Carrier I μ b rho δ) (s : ℕ → MS.C1dT I μ b rho δ)
    (hs : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 1 (MS.C1dT.fn I μ b rho δ (s n)))
    (hlim : Tendsto (fun n ↦ ‖toWeakRaw I μ b (s n) - v‖) atTop (𝓝 0)) :
    Integrable (fun p ↦ g p * (T (SeparationQuotient.mk v) : M → ℝ) p) (ν) ∧
    Tendsto (fun n ↦ ∫ p, g p * MS.C1dT.fn I μ b rho δ (s n) p ∂ν) atTop
      (𝓝 (∫ p, g p * (T (SeparationQuotient.mk v) : M → ℝ) p ∂ν)) := by
  have hm : Tendsto (fun n ↦ toWeak I μ b (s n)) atTop (𝓝 (SeparationQuotient.mk v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw I μ b (s n)) -
      SeparationQuotient.mk v‖) atTop (𝓝 0)
    simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hlim
  have hi : Integrable (fun p ↦ g p * (T (SeparationQuotient.mk v) : M → ℝ) p) (ν) := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) g (T (SeparationQuotient.mk v))
  have hc : Continuous (fun z : WeakW12.Space I μ b rho δ ↦ inner ℝ g (T z)) :=
    continuous_const.inner T.continuous
  have ht := (hc.tendsto (SeparationQuotient.mk v)).comp hm
  have ht' : Tendsto (fun n ↦ inner ℝ g (T (toWeak I μ b (s n)))) atTop
      (𝓝 (inner ℝ g (T (SeparationQuotient.mk v)))) := ht
  have he (n : ℕ) : inner ℝ g (T (toWeak I μ b (s n))) =
      ∫ p, g p * MS.C1dT.fn I μ b rho δ (s n) p ∂ν := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    apply integral_congr_ae
    filter_upwards [hT (s n) (hs n)] with p hp
    exact congrArg (fun a : ℝ ↦ g p * a) hp
  refine ⟨hi, ?_⟩
  have heq : inner ℝ g (T (SeparationQuotient.mk v)) =
      ∫ p, g p * (T (SeparationQuotient.mk v) : M → ℝ) p ∂ν := by
    simp only [L2.inner_def, Real.inner_apply]
  rw [heq] at ht'
  exact ht'.congr he

end SteklovLean.WeakPhysicalBoundaryLimit

/-- info: 'SteklovLean.WeakPhysicalBoundaryLimit.integrable_and_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakPhysicalBoundaryLimit.integrable_and_limit
