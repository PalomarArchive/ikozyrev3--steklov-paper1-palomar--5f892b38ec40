module

public import SteklovLean.OriginalFlatLocalization
public import SteklovLean.RiemannianWeakFluxL2

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff
namespace SteklovLean.RiemannianFlatLocalization
open RiemannianChartFlux
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)

/-- The intrinsic metric flux is its coordinate coefficient matrix applied to
the localized first readings wherever the scalar cutoff is locally one. -/
theorem flux_eq (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) {z : E} (hz : z ∈ ClosableManifold.chartU I c)
    (hψ : ψ =ᶠ[𝓝 z] fun _ ↦ 1) :
    RiemannianWeakFluxL2.flux I b c G i z =
      ∑ j : Fin 2, fluxCoeff I b c i j ((extChartAt I c).symm z) *
        OriginalFlatLocalization.first I b c ψ f G j z := by
  simp only [OriginalFlatLocalization.first_eq I b c ψ f G _ hz hψ,
    RiemannianWeakFluxL2.flux]

/-- At two shifted flat points, the intrinsic flux difference is exactly the
matrix flux difference formed from localized first readings. -/
theorem flux_difference (ψ f : E → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (y v : ℝ × ℝ) (h : ℝ)
    (h0 : (BasisPairJacobian.toPair b).symm y ∈ ClosableManifold.chartU I c)
    (h1 : (BasisPairJacobian.toPair b).symm (y + h • v) ∈ ClosableManifold.chartU I c)
    (hψ0 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (hψ1 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm (y + h • v))] fun _ ↦ 1) :
    PlaneDifferenceIntegration.quotient (fun x ↦ RiemannianWeakFluxL2.flux I b c G i
      ((BasisPairJacobian.toPair b).symm x)) v h y =
    PlaneDifferenceIntegration.quotient (fun x ↦ ∑ j : Fin 2,
      fluxCoeff I b c i j
        ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm x)) *
      OriginalFlatLocalization.first I b c ψ f G j
        ((BasisPairJacobian.toPair b).symm x)) v h y := by
  unfold PlaneDifferenceIntegration.quotient
  dsimp only
  rw [flux_eq I b c ψ f G i h0 hψ0, flux_eq I b c ψ f G i h1 hψ1]

end SteklovLean.RiemannianFlatLocalization

/-- info: 'SteklovLean.RiemannianFlatLocalization.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFlatLocalization.flux_eq

/-- info: 'SteklovLean.RiemannianFlatLocalization.flux_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFlatLocalization.flux_difference
