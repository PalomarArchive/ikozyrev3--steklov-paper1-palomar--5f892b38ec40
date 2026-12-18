module

public import SteklovLean.OriginalCompactEnergy
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorEnergyPropagation
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- One actual propagation step: control on a compact physical region gives
control on a chart rectangle whose strict interior meets its interior. The
previous estimate is the induction hypothesis, not the new target estimate. -/
theorem propagate (F : C2Immersion (M := M) I) (k : M) (p : ℝ × ℝ) (R S : ℝ)
    (hT : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ interior (extChartAt I k).target)
    {B : Set M} (hB : IsCompact B) {z : ℝ × ℝ}
    (hx : z.1 ∈ Ioo 0 R) (hy : z.2 ∈ Ioo 0 S)
    (hz : (extChartAt I k).symm (fromPair e (p+z)) ∈ interior B) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let q := fun w : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+w))
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    (∃ D > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      (∀ x ∈ (I).boundary M, f x = 0) →
      (∫ x in B, (f x)^2 ∂μ) ≤ D * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) →
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      (∀ x ∈ (I).boundary M, f x = 0) →
      (∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), (f x)^2 ∂μ) ≤
        C * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := by
  intro g instMetric instContinuous q μ hprev
  obtain ⟨D,hD,hprev⟩ := hprev
  obtain ⟨a,b,c,d,ha,haz,hzb,hb,hc,hcz,hzd,hd,hsub,hnhds,C,hC,hbound⟩ :=
    InteriorOpenOverlapEstimate.exists_bound e F k p R S hT isOpen_interior hx hy hz
  refine ⟨C*(1+D),by positivity,?_⟩
  intro f hf hs hzero
  have hf1 : ContMDiff I 𝓘(ℝ, ℝ) 1 f := hf.of_le (by norm_num)
  letI : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hmass : (∫ x in q '' ((Icc a b).prod (Icc c d)), (f x)^2 ∂μ) ≤ ∫ x in B, (f x)^2 ∂μ := by
    exact setIntegral_mono_set ((hf.continuous.pow 2).continuousOn.integrableOn_compact hB)
      (Filter.Eventually.of_forall (fun x ↦ sq_nonneg _))
      (Filter.Eventually.of_forall (fun x hx ↦ interior_subset (hsub hx)))
  have he : (∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), ‖ContGrad.grad I f x‖^2 ∂μ) ≤
      ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ :=
    setIntegral_le_integral (OriginalCompactEnergy.integrable_energy I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e) hf1 hs)
      (Filter.Eventually.of_forall (fun x ↦ sq_nonneg _))
  have hm := hmass.trans (hprev f hf hs hzero)
  have H := (hbound f hf1).trans (mul_le_mul_of_nonneg_left (add_le_add he hm) hC.le)
  calc
    _ ≤ C * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + D * ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) := H
    _ = _ := by ring

end SteklovLean.InteriorEnergyPropagation

/-- info: 'SteklovLean.InteriorEnergyPropagation.propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorEnergyPropagation.propagate
