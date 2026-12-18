module

public import SteklovLean.RiemannianModelFluxEquation
public import SteklovLean.RiemannianPairLocalL2
public import SteklovLean.LinearWeakPoissonTransport
public import SteklovLean.PlaneFluxTestIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianPairFluxEquation
open RiemannianChartArea DirichletEnergySeminorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (c : M) [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- The physical intrinsic Poisson equation in pair coordinates, with each
flux component integrable separately as required by the difference quotient
energy argument. -/
theorem equation (ρ : M → ℝ) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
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
    (hs : tsupport φ ⊆
      BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    let L := BasisPairJacobian.toPair b
    let A := fun i y ↦ RiemannianWeakFluxL2.flux I b c G i (L.symm y)
    let R := fun y ↦ area I b c ((extChartAt I c).symm (L.symm y)) *
      ρ ((extChartAt I c).symm (L.symm y))
    let w := fun i ↦ L (b i)
    (∀ i, Integrable (fun y ↦ fderiv ℝ φ y (w i) * A i y) volume) ∧
    Integrable (fun y ↦ φ y * R y) volume ∧
    (∑ i : Fin 2, ∫ y, fderiv ℝ φ y (w i) * A i y) =
      ∫ y, φ y * R y := by
  let L := BasisPairJacobian.toPair b
  let U := ClosableManifold.chartU I c
  let A := fun i y ↦ RiemannianWeakFluxL2.flux I b c G i (L.symm y)
  let R := fun y ↦ area I b c ((extChartAt I c).symm (L.symm y)) *
    ρ ((extChartAt I c).symm (L.symm y))
  let w := fun i ↦ L (b i)
  have Hmodel := RiemannianModelFluxEquation.equation I μ b c ρ G Hweak
  have ht := LinearWeakPoissonTransport.equation μ volume L Hmodel φ hφ hc hs
  have hA (i : Fin 2) : MemLp (A i) 2 (volume.restrict (tsupport φ)) := by
    exact RiemannianPairLocalL2.flux μ b hG c hc hs i
  obtain ⟨hi, hsum⟩ := PlaneFluxTestIntegral.components φ hφ hc A w hA
  have hleft : (∫ y, ∑ i, A i y * fderiv ℝ φ y (w i)) =
      ∑ i, ∫ y, fderiv ℝ φ y (w i) * A i y := by
    calc
      _ = ∫ y, ∑ i, fderiv ℝ φ y (w i) * A i y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y ↦ by
          apply Finset.sum_congr rfl
          intro i _
          exact mul_comm _ _
      _ = _ := hsum
  refine ⟨hi, ?_, ?_⟩
  · simpa only [mul_comm] using ht.2.1
  · rw [← hleft]
    simpa only [A, R, w, L, U, mul_comm] using ht.2.2

end SteklovLean.RiemannianPairFluxEquation

/-- info: 'SteklovLean.RiemannianPairFluxEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxEquation.equation
