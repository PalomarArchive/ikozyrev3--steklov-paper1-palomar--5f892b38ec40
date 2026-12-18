module

public import SteklovLean.WeakW12CompletionEquiv
public import SteklovLean.Paper1WeakCompactTrace
public import SteklovLean.Paper1WeakDensity

@[expose] public section

/-! # The full weak trace and bounded extensions of classical boundary values
The comparison applies to any bounded operator on the original C1 completion
with the literal boundary reading. It does not assume a second-order carrier
has already been identified with that first-order completion.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12ClassicalTrace
open WeakW12Classical WeakW12ClassicalCompletion WeakW12CompletionEquiv
open FullChartAffineWeakJet BoundaryInteriorAtlas FullChartGlobalBoundaryMeasure
open ImmersionCoordinates MS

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

/-- Literal classical boundary values in the actual physical length measure. -/
def ClassicalReading (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ
    (halfSpaceBasis e) rho δ →L[ℝ] BoundaryL2 e C F hboundary) : Prop :=
  ∀ u : C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1
      (C1dT.fn _ μ (halfSpaceBasis e) rho δ u) →
    (T (toWeak _ μ (halfSpaceBasis e) u) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary]
      C1dT.fn _ μ (halfSpaceBasis e) rho δ u

variable (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hrho hpos in
/-- The existing geometric weak trace supplies literal readings on every C1 input. -/
theorem exists_compact_classical_trace :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
        BoundaryL2 e C F hboundary,
      IsCompactOperator T ∧ ClassicalReading e μ C F hboundary T := by
  obtain ⟨T, hT, hread⟩ := WeakW12GlobalCompactTrace.exists_global_compact_trace
    e μ C F hrho hpos hboundary
  refine ⟨T, hT, fun u hu ↦ ?_⟩
  exact hread (toWeakRaw _ μ (halfSpaceBasis e) u) (C1dT.fn _ μ (halfSpaceBasis e) rho δ u)
    (Filter.Eventually.of_forall fun _ ↦ rfl) hu

/-- Classical boundary reading determines the full weak trace when geometric
density has supplied surjectivity of the original completion map. -/
theorem eq_of_classical_reading
    (happrox : Paper1WeakDensity.HasSmoothApprox e μ rho δ)
    (T S : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary)
    (hT : ClassicalReading e μ C F hboundary T) (hS : ClassicalReading e μ C F hboundary S) : T = S := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨s, hs, hlim⟩ := happrox u
  have ht : Tendsto (fun n ↦ toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (s n))
      atTop (𝓝 (SeparationQuotient.mk u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw _ μ (halfSpaceBasis e) (s n)) -
      SeparationQuotient.mk u‖) atTop (𝓝 0)
    simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hlim
  have he (n : ℕ) : T (toWeak _ μ (halfSpaceBasis e) (s n)) =
      S (toWeak _ μ (halfSpaceBasis e) (s n)) :=
    Lp.ext ((hT (s n) ((hs n).1.of_le (by simp))).trans
      (hS (s n) ((hs n).1.of_le (by simp))).symm)
  exact tendsto_nhds_unique ((T.continuous.tendsto _).comp ht)
    ((tendsto_congr (fun n ↦ (he n).symm)).mp ((S.continuous.tendsto _).comp ht))

include hrho hpos in
/-- Geometric smooth density gives a compact physical trace uniquely fixed by C1 readings. -/
theorem exists_unique_compact_classical_trace
    (happrox : Paper1WeakDensity.HasSmoothApprox e μ rho δ) :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
        BoundaryL2 e C F hboundary,
      IsCompactOperator T ∧ ClassicalReading e μ C F hboundary T ∧
      ∀ S, ClassicalReading e μ C F hboundary S → S = T := by
  obtain ⟨T, hc, hT⟩ := exists_compact_classical_trace e μ C F hboundary hrho hpos (δ := δ)
  exact ⟨T, hc, hT, fun S hS ↦ eq_of_classical_reading e μ C F hboundary happrox S T hS hT⟩

set_option maxHeartbeats 800000 in
/-- Any bounded extension of the same classical boundary values to the
original completion is exactly the full weak trace composed with its canonical map. -/
theorem completion_operator_eq
    (happrox : Paper1WeakDensity.HasSmoothApprox e μ rho δ)
    (hsurj : Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e)
      μ (halfSpaceBasis e) (δ := δ) hrho hpos))
    (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary) (hT : ClassicalReading e μ C F hboundary T)
    (R : W12 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary)
    (hR : ∀ u : C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1
        (C1dT.fn _ μ (halfSpaceBasis e) rho δ u) →
      (R (u : W12 _ μ (halfSpaceBasis e) rho δ) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary]
        C1dT.fn _ μ (halfSpaceBasis e) rho δ u) :
    R = T.comp (completionToWeak _ μ (halfSpaceBasis e) hrho hpos) := by
  let A := completionEquiv ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) hrho hpos hsurj
  let S := R.comp A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ClassicalReading e μ C F hboundary S := by
    intro u hu
    change (R (A.symm (toWeak _ μ (halfSpaceBasis e) u)) : M → ℝ) =ᵐ[_] _
    rw [completionEquiv_symm_coe _ μ (halfSpaceBasis e) hrho hpos hsurj u]
    exact hR u hu
  have he := eq_of_classical_reading e μ C F hboundary happrox S T hS hT
  apply ContinuousLinearMap.ext
  intro x
  have hx := DFunLike.congr_fun he (A x)
  have hx' : R x = T (A x) := by
    simpa only [S, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] using hx
  exact hx'.trans (congrArg T (completionEquiv_apply _ μ (halfSpaceBasis e) hrho hpos hsurj x))

/-- The actual full weak operator gives a compact bounded classical extension. -/
theorem completion_operator_compact
    (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C F hboundary) (hT : IsCompactOperator T) :
    IsCompactOperator (T.comp (completionToWeak _ μ (halfSpaceBasis e) hrho hpos)) :=
  hT.comp_clm _

end SteklovLean.WeakW12ClassicalTrace

/-- info: 'SteklovLean.WeakW12ClassicalTrace.ClassicalReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.ClassicalReading

/-- info: 'SteklovLean.WeakW12ClassicalTrace.exists_compact_classical_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.exists_compact_classical_trace

/-- info: 'SteklovLean.WeakW12ClassicalTrace.eq_of_classical_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.eq_of_classical_reading

/-- info: 'SteklovLean.WeakW12ClassicalTrace.exists_unique_compact_classical_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.exists_unique_compact_classical_trace

/-- info: 'SteklovLean.WeakW12ClassicalTrace.completion_operator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.completion_operator_eq

/-- info: 'SteklovLean.WeakW12ClassicalTrace.completion_operator_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ClassicalTrace.completion_operator_compact
