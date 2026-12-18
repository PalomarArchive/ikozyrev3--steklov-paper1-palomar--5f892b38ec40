module

public import SteklovLean.BoundaryChartEnergyTest
public import SteklovLean.RiemannianChartPhysicalIntegration
public import SteklovLean.RiemannianChartFlux

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryWeakPoissonTransport
open RiemannianChartArea RiemannianChartFlux DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E) (c : M)
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- An intrinsic physical weak Poisson equation yields the full-target
coefficient identity for zero-Dirichlet chart tests. This is the arbitrary
Riemannian-metric counterpart of the earlier immersion transport. -/
theorem coordinate_equation (ρ : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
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
    (w : E → ℝ) (hw : ContDiffOn ℝ 2 w (range I))
    (hc : IsCompact (tsupport w ∩ range I))
    (hs : tsupport w ∩ range I ⊆ (extChartAt I c).target)
    (h0 : ∀ y ∈ frontier (range I), w y = 0) :
    let q := (extChartAt I c).symm
    let A := fun y ↦ area I b c (q y) *
      ∑ i, ∑ j, (chartGram I b c (q y))⁻¹ i j *
        G (q y) (chartFrameFib I c (q y) (b j)) *
          fderivWithin ℝ w (range I) y (b i)
    let B := fun y ↦ area I b c (q y) * ρ (q y) * w y
    Integrable A (μ.restrict (extChartAt I c).target) ∧
    Integrable B (μ.restrict (extChartAt I c).target) ∧
    (∫ y in (extChartAt I c).target, A y ∂μ) =
      ∫ y in (extChartAt I c).target, B y ∂μ := by
  let ν : Measure M := Pointwise.riemannianMeasure I μ b
  let v := BoundaryChartEnergyTest.test I ν c w hw hc hs h0
  have hh := Hweak v
  have hvs : tsupport (fn I ν v) ⊆ (chartAt H c).source :=
    (BoundaryChartEnergyTest.support_control I c hc hs).2
  have hpa := RiemannianChartPhysicalIntegration.integrable_integral_area I c μ b
    (fun p ↦ G p (ContGrad.grad I (fn I ν v) p))
  have hpb := RiemannianChartPhysicalIntegration.integrable_integral_area I c μ b
    (fun p ↦ ρ p * fn I ν v p)
  let q := (extChartAt I c).symm
  let A := fun y ↦ area I b c (q y) *
    ∑ i, ∑ j, (chartGram I b c (q y))⁻¹ i j *
      G (q y) (chartFrameFib I c (q y) (b j)) *
        fderivWithin ℝ w (range I) y (b i)
  let B := fun y ↦ area I b c (q y) * ρ (q y) * w y
  have heA : (fun y ↦ area I b c (q y) *
      G (q y) (ContGrad.grad I (fn I ν v) (q y)))
      =ᵐ[μ.restrict (extChartAt I c).target] A := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    have hp : q y ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    dsimp only [A]
    rw [RiemannianChartFlux.covector_grad_eq I b c (q y) hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact BoundaryChartEnergyTest.derivative I ν c w hw hc hs h0 b i hy
  have heB : (fun y ↦ area I b c (q y) * (ρ (q y) * fn I ν v (q y)))
      =ᵐ[μ.restrict (extChartAt I c).target] B := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    dsimp only [B]
    rw [show fn I ν v (q y) = w y from
      BoundaryChartEnergyTest.reading I ν c w hw hc hs h0 hy]
    exact (mul_assoc _ _ _).symm
  have hsa : (∫ p in (chartAt H c).source,
      G p (ContGrad.grad I (fn I ν v) p) ∂ν) =
      ∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I (fun ht ↦ hp (hvs ht)), map_zero]
  have hsb : (∫ p in (chartAt H c).source, ρ p * fn I ν v p ∂ν) =
      ∫ p, ρ p * fn I ν v p ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hp (hvs ht)), mul_zero]
  refine ⟨((hpa.1.mp hh.1.integrableOn).congr heA),
    ((hpb.1.mp hh.2.1.integrableOn).congr heB), ?_⟩
  exact (integral_congr_ae heA).symm.trans (hpa.2.symm.trans
    (hsa.trans (hh.2.2.trans (hsb.symm.trans (hpb.2.trans (integral_congr_ae heB))))))

end SteklovLean.RiemannianBoundaryWeakPoissonTransport

/-- info: 'SteklovLean.RiemannianBoundaryWeakPoissonTransport.coordinate_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryWeakPoissonTransport.coordinate_equation
