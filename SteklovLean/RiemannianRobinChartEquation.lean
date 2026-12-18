module

public import SteklovLean.RobinBoundaryChartTest
public import SteklovLean.RiemannianBoundaryLengthIntegration
public import SteklovLean.RiemannianChartPhysicalIntegration
public import SteklovLean.RiemannianChartFlux

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinChartEquation
open RiemannianChartArea RiemannianChartFlux RobinEnergySeminorm
open FullChartBoundaryParameter RiemannianBoundaryLength RiemannianGlobalBoundaryMeasure
open FullChartAffineWeakJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The actual weak Robin equation transports to a full boundary chart.
The bulk coefficients are the area-weighted inverse Gram matrix; both
boundary terms retain the true length density. Test boundary values are
unrestricted, and all three coordinate integrands are integrable. -/
theorem coordinate_equation (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * fn I μ ν v p ∂ν) = ∫ p, ρ p * fn I μ ν v p ∂ν) →
      ∀ (w : E → ℝ), ContDiffOn ℝ 2 w (range I) →
        IsCompact (tsupport w ∩ range I) →
        tsupport w ∩ range I ⊆ (extChartAt I c).target →
        let q := (extChartAt I c).symm
        let A := fun y ↦ area I b c (q y) *
          ∑ i, ∑ j, (chartGram I b c (q y))⁻¹ i j *
            G (q y) (chartFrameFib I c (q y) (b j)) * fderivWithin ℝ w (range I) y (b i)
        let B := fun t ↦ density e g z c t * τ (physicalPoint e z c t) * w (linePoint e z t)
        let R := fun t ↦ density e g z c t * ρ (physicalPoint e z c t) * w (linePoint e z t)
        Integrable A ((b).addHaar.restrict (extChartAt I c).target) ∧
        Integrable B (volume.restrict (parameterDomain e z c)) ∧
        Integrable R (volume.restrict (parameterDomain e z c)) ∧
        (∫ y in (extChartAt I c).target, A y ∂(b).addHaar) +
          (∫ t in parameterDomain e z c, B t) = ∫ t in parameterDomain e z c, R t := by
  intro instMetric instContinuous μ ν G Hweak w hw hc hs q A B R
  let v := RobinBoundaryChartTest.test I μ ν c w hw hc hs
  have hh := Hweak v
  have hvs : tsupport (fn I μ ν v) ⊆ (chartAt (EuclideanHalfSpace 2) c).source :=
    (BoundaryChartEnergyTest.support_control I c hc hs).2
  have hpa := RiemannianChartPhysicalIntegration.integrable_integral_area I c (b).addHaar b
    (fun p ↦ G p (ContGrad.grad I (fn I μ ν v) p))
  have heA : (fun y ↦ area I b c (q y) * G (q y) (ContGrad.grad I (fn I μ ν v) (q y)))
      =ᵐ[(b).addHaar.restrict (extChartAt I c).target] A := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    have hp : q y ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    dsimp only [A]
    rw [RiemannianChartFlux.covector_grad_eq I b c (q y) hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact RobinBoundaryChartTest.derivative I μ ν c w hw hc hs b i hy
  have hsa : (∫ p in (chartAt (EuclideanHalfSpace 2) c).source,
      G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) =
      ∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I (fun ht ↦ hp (hvs ht)), map_zero]
  have hboundary (k : M → ℝ) (hk : Integrable (fun p ↦ k p * fn I μ ν v p) ν) :
      Integrable (fun t ↦ density e g z c t * k (physicalPoint e z c t) * w (linePoint e z t))
        (volume.restrict (parameterDomain e z c)) ∧
      (∫ p, k p * fn I μ ν v p ∂ν) = ∫ t in parameterDomain e z c,
        density e g z c t * k (physicalPoint e z c t) * w (linePoint e z t) := by
    have h := RiemannianBoundaryLengthIntegration.integrable_integral_length e C g hb c z hz
      (fun p ↦ k p * fn I μ ν v p) hk.integrableOn
    have he : (fun t ↦ density e g z c t *
        (k (physicalPoint e z c t) * fn I μ ν v (physicalPoint e z c t)))
        =ᵐ[volume.restrict (parameterDomain e z c)]
        (fun t ↦ density e g z c t * k (physicalPoint e z c t) * w (linePoint e z t)) := by
      filter_upwards [ae_restrict_mem (isOpen_parameterDomain e z c hz).measurableSet] with t ht
      rw [show fn I μ ν v (physicalPoint e z c t) = w (linePoint e z t) from
        RobinBoundaryChartTest.reading I μ ν c w hw hc hs ht]
      exact (mul_assoc _ _ _).symm
    have hsource : (∫ p in (chartAt (EuclideanHalfSpace 2) c).source,
        k p * fn I μ ν v p ∂ν) = ∫ p, k p * fn I μ ν v p ∂ν := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hp (hvs ht)), mul_zero]
    exact ⟨h.1.congr he, hsource.symm.trans (h.2.trans (integral_congr_ae he))⟩
  have hB := hboundary τ hh.2.1
  have hR := hboundary ρ hh.2.2.1
  refine ⟨(hpa.1.mp hh.1.integrableOn).congr heA, hB.1, hR.1, ?_⟩
  have ha := (integral_congr_ae heA).symm.trans (hpa.2.symm.trans hsa)
  calc
    _ = (∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) +
        ∫ p, τ p * fn I μ ν v p ∂ν := congrArg₂ (· + ·) ha hB.2.symm
    _ = ∫ p, ρ p * fn I μ ν v p ∂ν := hh.2.2.2
    _ = _ := hR.2

end SteklovLean.RiemannianRobinChartEquation

/-- info: 'SteklovLean.RiemannianRobinChartEquation.coordinate_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinChartEquation.coordinate_equation
