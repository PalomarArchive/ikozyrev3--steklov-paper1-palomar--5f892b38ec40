module

public import SteklovLean.BasisPairJacobian
public import SteklovLean.LinearWeakPoissonTransport
public import SteklovLean.RiemannianModelFluxEquation

@[expose] public section

/-!
# The intrinsic weak Poisson equation in standard pair coordinates

The geometric flux equation is first proved in the arbitrary two-dimensional
model space of a manifold chart.  The basis comparison
`BasisPairJacobian.toPair` sends the selected chart basis to the literal axes
of `ℝ × ℝ`.  Haar change of variables therefore transports the whole weak
equation, including both integrability statements, without rescaling its
right-hand side: the same positive Jacobian multiplies and cancels from both
integrals.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairModelFluxEquation

open RiemannianChartArea
open DirichletEnergySeminorm

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (c : M) [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The physical weak Poisson equation written on `ℝ × ℝ` in the axes fixed
by the actual chart basis. -/
theorem equation (ρ : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hweak : ∀ v : Test I (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (fn I (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ ρ p * fn I (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, G p (ContGrad.grad I
          (fn I (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, ρ p * fn I (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    Integrable (fun y ↦ ∑ i, RiemannianWeakFluxL2.flux I b c G i
      ((BasisPairJacobian.toPair b).symm y) *
        fderiv ℝ φ y (Basis.finTwoProd ℝ i)) volume ∧
    Integrable (fun y ↦ area I b c
      ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) *
        ρ ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) * φ y) volume ∧
    (∫ y, ∑ i, RiemannianWeakFluxL2.flux I b c G i
      ((BasisPairJacobian.toPair b).symm y) *
        fderiv ℝ φ y (Basis.finTwoProd ℝ i)) =
      ∫ y, area I b c
        ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) *
          ρ ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) * φ y := by
  have Hmodel : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ClosableManifold.chartU I c →
      Integrable (fun z ↦ ∑ i, RiemannianWeakFluxL2.flux I b c G i z *
        fderiv ℝ ψ z (b i)) μ ∧
      Integrable (fun z ↦ area I b c ((extChartAt I c).symm z) *
        ρ ((extChartAt I c).symm z) * ψ z) μ ∧
      (∫ z, ∑ i, RiemannianWeakFluxL2.flux I b c G i z *
        fderiv ℝ ψ z (b i) ∂μ) =
        ∫ z, area I b c ((extChartAt I c).symm z) *
          ρ ((extChartAt I c).symm z) * ψ z ∂μ :=
    fun ψ hψ hψc hψs ↦
      RiemannianModelFluxEquation.equation I μ b c ρ G Hweak ψ hψ hψc hψs
  have H := LinearWeakPoissonTransport.equation μ volume
    (BasisPairJacobian.toPair b)
    (g := fun i z ↦ RiemannianWeakFluxL2.flux I b c G i z)
    (r := fun z ↦ area I b c ((extChartAt I c).symm z) *
      ρ ((extChartAt I c).symm z))
    (v := fun i ↦ b i) (U := ClosableManifold.chartU I c) Hmodel
      φ hφ hc hs
  simpa only [BasisPairJacobian.toPair_basis] using H

end SteklovLean.RiemannianPairModelFluxEquation

/-- info: 'SteklovLean.RiemannianPairModelFluxEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairModelFluxEquation.equation
