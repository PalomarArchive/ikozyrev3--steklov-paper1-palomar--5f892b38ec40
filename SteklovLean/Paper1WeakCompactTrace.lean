module

public import SteklovLean.WeakW12GlobalCompactTrace
public import SteklovLean.ImmersionPullbackMetric
public import SteklovLean.RegularEndCutoffWeight

@[expose] public section

/-! # Compact full weak trace for the induced metric and the paper weight
The metric and boundary length come from the same original immersion. The
regular-end specialization uses the actual end-local radial cutoff weight and
the whole weak scalar source, without the earlier C¹ completion.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.Paper1WeakCompactTrace
open WeakW12Carrier WeakW12GlobalCompactTrace FullChartAffineWeakJet
open BoundaryInteriorAtlas FullChartGlobalBoundaryMeasure ImmersionCoordinates
open ImmersionPullbackMetric RegularEndCutoffWeight
open RegularEndCompactCore (ExteriorRegularGraphEnd)

section General

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (rho : M → ℝ) (δ : ℝ)
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

section Metric
variable
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- Exactly one compact bounded trace and its literal C¹ boundary reading.
This proposition is a conclusion, never an analytic input. -/
def HasTrace : Prop :=
  ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary,
    IsCompactOperator T ∧
    ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ),
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[
        MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f →
      ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f →
      (T (SeparationQuotient.mk u) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary] f

end Metric

/-- The interior metric and actual boundary length are induced by the same F. -/
theorem exists_induced_trace (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    HasTrace e μ rho δ C F hboundary := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact exists_global_compact_trace e μ C F hrho hpos hboundary

end General

section RegularEnd

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] GraphBase)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv))
  (F : C2Immersion (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv))
  (hboundary : IsCompact
    (((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv).boundary M))

/-- The pinned weighted trace theorem on the full weak space, for the actual
end-local radial cutoff and the metric induced by the original immersion.
An isometric model identification and ordinary Euclidean volume fix the
interior volume normalization. No trace, density or compactness is an input. -/
theorem exists_regular_end_trace (D : ExteriorRegularGraphEnd F) {R₀ : ℝ}
    (hDR : D.R < R₀) (hR₀ : 1 < R₀) (δ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    HasTrace e.toContinuousLinearEquiv (volume : Measure GraphBase)
      (endWeight D R₀) δ C F hboundary := by
  exact exists_induced_trace e.toContinuousLinearEquiv volume (endWeight D R₀) δ C F hboundary
    (contMDiff_two_endWeight D hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_endWeight D hR₀.le p))

end RegularEnd

end SteklovLean.Paper1WeakCompactTrace

/-- info: 'SteklovLean.Paper1WeakCompactTrace.HasTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakCompactTrace.HasTrace

/-- info: 'SteklovLean.Paper1WeakCompactTrace.exists_induced_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakCompactTrace.exists_induced_trace

/-- info: 'SteklovLean.Paper1WeakCompactTrace.exists_regular_end_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakCompactTrace.exists_regular_end_trace
