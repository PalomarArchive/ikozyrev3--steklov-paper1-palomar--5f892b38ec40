module

public import SteklovLean.RiemannianIsothermalTangentMetric
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicConformalChartTransition
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]




open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation






/-- Actual inverse manifold differential factors through the TRUE overlap
transition; no ambient immersion or prescribed transition jet is used. -/
theorem transition_factorization (p q : OpenPartialHomeomorph M (ℝ × ℝ))
    (hpi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ q.symm q.target)
    {z : ℝ × ℝ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) :
    DifferentiableAt ℝ (q ∘ p.symm) z ∧
      mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm z =
        (mfderiv 𝓘(ℝ,ℝ × ℝ) I q.symm (q (p.symm z))).comp
          (fderiv ℝ (q ∘ p.symm) z) := by
  have hpin := hpi.contMDiffAt (p.open_target.mem_nhds hz)
  have hqsn := hqs.contMDiffAt (q.open_source.mem_nhds hzin)
  have hT := (hqsn.comp z hpin).contDiffAt
  have hqinv := hqi.contMDiffAt (q.open_target.mem_nhds (q.map_source hzin))
  have hN : ∀ᶠ w in 𝓝 z, p.symm w ∈ q.source :=
    hpin.continuousAt.preimage_mem_nhds (q.open_source.mem_nhds hzin)
  have heq : (q.symm ∘ (q ∘ p.symm)) =ᶠ[𝓝 z] p.symm := by
    filter_upwards [hN] with w hw
    exact q.left_inv hw
  refine ⟨hT.differentiableAt (by simp),?_⟩
  have hd := mfderiv_comp z (hqinv.mdifferentiableAt (by simp))
    (hT.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  exact heq.mfderiv_eq.symm.trans hd

/-- Exact positive metric ratio on the GENUINE overlap, using the ORIGINAL
intrinsic fiber metric on both inverse manifold differentials. -/
theorem transition_metric (p q : OpenPartialHomeomorph M (ℝ × ℝ))
    (hpi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ q.symm q.target)
    (kp kq : (ℝ × ℝ) → ℝ) (hqpos : ∀ w ∈ q.target, 0 < kq w)
    (hpm : ∀ w ∈ p.target, ∀ ξ η : ℝ × ℝ,
      metricOn I (p.symm w) (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm w ξ)
        (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm w η) = kp w * (ξ.1*η.1+ξ.2*η.2))
    (hqm : ∀ w ∈ q.target, ∀ ξ η : ℝ × ℝ,
      metricOn I (q.symm w) (mfderiv 𝓘(ℝ,ℝ × ℝ) I q.symm w ξ)
        (mfderiv 𝓘(ℝ,ℝ × ℝ) I q.symm w η) = kq w * (ξ.1*η.1+ξ.2*η.2))
    {z : ℝ × ℝ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) (ξ η : ℝ × ℝ) :
    (fderiv ℝ (q ∘ p.symm) z ξ).1 * (fderiv ℝ (q ∘ p.symm) z η).1 +
      (fderiv ℝ (q ∘ p.symm) z ξ).2 * (fderiv ℝ (q ∘ p.symm) z η).2 =
      (kp z / kq (q (p.symm z))) * (ξ.1*η.1+ξ.2*η.2) := by
  have hd := (transition_factorization I p q hpi hqs hqi hz hzin).2
  have hm := hpm z hz ξ η
  rw [hd] at hm
  change metricOn I (p.symm z)
    (mfderiv 𝓘(ℝ,ℝ × ℝ) I q.symm (q (p.symm z)) (fderiv ℝ (q ∘ p.symm) z ξ))
    (mfderiv 𝓘(ℝ,ℝ × ℝ) I q.symm (q (p.symm z)) (fderiv ℝ (q ∘ p.symm) z η)) =
    kp z * (ξ.1*η.1+ξ.2*η.2) at hm
  have hqm' := hqm _ (q.map_source hzin)
    (fderiv ℝ (q ∘ p.symm) z ξ) (fderiv ℝ (q ∘ p.symm) z η)
  rw [q.left_inv hzin] at hqm'
  have hscalar : kq (q (p.symm z)) *
      ((fderiv ℝ (q ∘ p.symm) z ξ).1 * (fderiv ℝ (q ∘ p.symm) z η).1 +
       (fderiv ℝ (q ∘ p.symm) z ξ).2 * (fderiv ℝ (q ∘ p.symm) z η).2) =
      kp z * (ξ.1*η.1+ξ.2*η.2) := hqm'.symm.trans hm
  have hn := (hqpos _ (q.map_source hzin)).ne'
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using hscalar

/-- The actual overlap transition is smooth on its full genuine source. -/
theorem transition_smooth (p q : OpenPartialHomeomorph M (ℝ × ℝ))
    (hpi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ q q.source) :
    ContDiffOn ℝ ∞ (p.symm.trans q) (p.symm.trans q).source := by
  intro z hz
  have hp := hpi.contMDiffAt (p.open_target.mem_nhds hz.1)
  have hq := hqs.contMDiffAt (q.open_source.mem_nhds hz.2)
  exact ((hq.comp z hp).contDiffAt).contDiffWithinAt

/-- Construct a covering family at ALL original points and prove actual
transition compatibility from the original intrinsic metric. No compatible
atlas is an input. The target is the explicit real coordinate pair. -/
theorem exists_chart_family [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
    ∃ (e : M → OpenPartialHomeomorph M (ℝ × ℝ)) (κ : M → (ℝ × ℝ) → ℝ),
      (∀ c : M, c ∈ (e c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ (e c) (e c).source ∧
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ (e c).symm (e c).target ∧
        ∀ z ∈ (e c).target, 0 < κ c z ∧ ∀ ξ η : ℝ × ℝ,
          metricOn I ((e c).symm z)
            (mfderiv 𝓘(ℝ,ℝ × ℝ) I (e c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℝ × ℝ) I (e c).symm z η) =
            κ c z * (ξ.1*η.1+ξ.2*η.2)) ∧
      (∀ p q : M, ContDiffOn ℝ ∞ ((e p).symm.trans (e q)) ((e p).symm.trans (e q)).source) ∧
      (∀ p q : M, ∀ z ∈ ((e p).symm.trans (e q)).source, ∀ ξ η : ℝ × ℝ,
        (fderiv ℝ ((e q) ∘ (e p).symm) z ξ).1 *
          (fderiv ℝ ((e q) ∘ (e p).symm) z η).1 +
        (fderiv ℝ ((e q) ∘ (e p).symm) z ξ).2 *
          (fderiv ℝ ((e q) ∘ (e p).symm) z η).2 =
        (κ p z / κ q ((e q) ((e p).symm z))) * (ξ.1*η.1+ξ.2*η.2)) := by
  have H := fun c : M ↦ RiemannianIsothermalTangentMetric.exists_conformal_chart_at I b c
  choose e κ hc hf hi hm using H
  refine ⟨e,κ,(fun c ↦ ⟨hc c,hf c,hi c,hm c⟩),?_,?_⟩
  · intro p q
    exact transition_smooth I (e p) (e q) (hi p) (hf q)
  · intro p q z hz ξ η
    exact transition_metric I (e p) (e q) (hi p) (hf q) (hi q) (κ p) (κ q)
      (fun w hw ↦ (hm q w hw).1)
      (fun w hw ↦ (hm p w hw).2) (fun w hw ↦ (hm q w hw).2)
      hz.1 hz.2 ξ η

end SteklovLean.IntrinsicConformalChartTransition
/-- info: 'SteklovLean.IntrinsicConformalChartTransition.transition_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicConformalChartTransition.transition_factorization
/-- info: 'SteklovLean.IntrinsicConformalChartTransition.transition_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicConformalChartTransition.transition_metric

/-- info: 'SteklovLean.IntrinsicConformalChartTransition.transition_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicConformalChartTransition.transition_smooth

/-- info: 'SteklovLean.IntrinsicConformalChartTransition.exists_chart_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicConformalChartTransition.exists_chart_family
