module

public import SteklovLean.BoundaryChartEnergyTest
public import SteklovLean.OriginalChartPhysicalIntegration
public import SteklovLean.ImmersionCovectorEnergy

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.BoundaryWeakPoissonTransport
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E) (c : M)

/-- The original physical weak equation yields the full-target coefficient
identity for C2-within-range zero-Dirichlet tests, including boundary supports.
Both actual coefficient integrands are integrable. -/
theorem coordinate_equation (F : C2Immersion (M := M) I) (ρ : M → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I μ b
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        Integrable (fun p ↦ ρ p * fn I ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p, ρ p * fn I ν v p ∂ν) →
      ∀ (w : E → ℝ), ContDiffOn ℝ 2 w (range I) →
        IsCompact (tsupport w ∩ range I) →
        tsupport w ∩ range I ⊆ (extChartAt I c).target →
        (∀ y ∈ frontier (range I), w y = 0) →
        let q := (extChartAt I c).symm
        let A := fun y ↦ area F b c (q y) *
          ∑ i, ∑ j, (gram F b c (q y))⁻¹ i j *
            G (q y) (chartFrameFib I c (q y) (b j)) * fderivWithin ℝ w (range I) y (b i)
        let B := fun y ↦ area F b c (q y) * ρ (q y) * w y
        Integrable A (μ.restrict (extChartAt I c).target) ∧
        Integrable B (μ.restrict (extChartAt I c).target) ∧
        (∫ y in (extChartAt I c).target, A y ∂μ) =
          ∫ y in (extChartAt I c).target, B y ∂μ := by
  intro g instMetric instContinuous ν G Hweak w hw hc hs h0 q A B
  let v := BoundaryChartEnergyTest.test I ν c w hw hc hs h0
  have hh := Hweak v
  have hvs : tsupport (fn I ν v) ⊆ (chartAt H c).source :=
    (BoundaryChartEnergyTest.support_control I c hc hs).2
  have hpa := OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F
    (fun p ↦ G p (ContGrad.grad I (fn I ν v) p))
  have hpb := OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F
    (fun p ↦ ρ p * fn I ν v p)
  have heA : (fun y ↦ area F b c (q y) * G (q y) (ContGrad.grad I (fn I ν v) (q y)))
      =ᵐ[μ.restrict (extChartAt I c).target] A := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    have hp : q y ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    dsimp only [A]
    rw [ImmersionCovectorEnergy.covector_grad_eq F b c (q y) hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact BoundaryChartEnergyTest.derivative I ν c w hw hc hs h0 b i hy
  have heB : (fun y ↦ area F b c (q y) * (ρ (q y) * fn I ν v (q y)))
      =ᵐ[μ.restrict (extChartAt I c).target] B := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    dsimp only [B]
    rw [show fn I ν v (q y) = w y from BoundaryChartEnergyTest.reading I ν c w hw hc hs h0 hy]
    exact (mul_assoc _ _ _).symm
  have hsa : (∫ p in (chartAt H c).source, G p (ContGrad.grad I (fn I ν v) p) ∂ν) =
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

end SteklovLean.BoundaryWeakPoissonTransport

/-- info: 'SteklovLean.BoundaryWeakPoissonTransport.coordinate_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakPoissonTransport.coordinate_equation
