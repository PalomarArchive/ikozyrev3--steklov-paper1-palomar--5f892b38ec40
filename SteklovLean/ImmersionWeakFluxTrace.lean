module

public import SteklovLean.CompatibleWeakFlux
public import SteklovLean.ImmersionFluxHessianTrace

@[expose] public section

/-! # Weak flux divergence is the original induced Hessian trace
The induced metric is installed explicitly. The pointwise tensor trace formula
uses the old Gram operator, so no independent Laplacian is introduced.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.ImmersionWeakFluxTrace
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ImmersionFluxDerivatives
open IntrinsicHessianTrace RiemannianGradient ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E)

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Every raw tensor has the old intrinsic trace in any valid chart, pointwise. -/
theorem weakTrace_eq (A : WeakW22Atlas (M := M) I) (c p : M)
    (hp : p ∈ (chartAt H c).source) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : WeakW22Raw I A, weakIntrinsicHessianTrace I A u p =
      ∑ i, ∑ j, (gram F b c p)⁻¹ i j *
        u.hessian p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  let : FiniteDimensional ℝ (TangentSpace I p) := VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hpbase : p ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  have ht := IntrinsicChartNorm.inverseGram_trace_eq_intrinsicTrace
    (trivializationAt E (TangentSpace I) c) b hpbase (u.hessian p)
  change intrinsicTrace (u.hessian p) = _
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [ImmersionFluxHessianTrace.inverse_gramOp_apply F b c p hp]
  simp only [Matrix.mulVec, dotProduct, frame, chartFrameFib, chartFrame_eq_symmL I hp]
  rfl

/-- The sum of actual weak flux derivatives is area times the unchanged trace-Hessian Laplacian. -/
theorem sum_fluxDerivative_eq_area_trace
    (μ : Measure E) [μ.IsAddHaarMeasure] (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M) {z : E}
    (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      (∑ i, CompatibleWeakFlux.fluxDerivative I μ b F rho δ hE C c u i z) =
        area F b c ((extChartAt I c).symm z) *
          weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1)
            ((extChartAt I c).symm z) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  rw [weakTrace_eq I F b (C.fullAtlas I) c _ hp]
  simpa only [fluxCoeff, Finset.mul_sum, mul_assoc] using
    CompatibleWeakFlux.sum_fluxDerivative I μ b F rho δ hE C c u hz

end SteklovLean.ImmersionWeakFluxTrace

/-- info: 'SteklovLean.ImmersionWeakFluxTrace.weakTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionWeakFluxTrace.weakTrace_eq

/-- info: 'SteklovLean.ImmersionWeakFluxTrace.sum_fluxDerivative_eq_area_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionWeakFluxTrace.sum_fluxDerivative_eq_area_trace
