module

public import SteklovLean.OriginalChartHarmonicity
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct

@[expose] public section

/-! Compatibility of genuine original complex charts from their actual immersion metrics. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.OriginalConformalChartTransition
open ImmersionCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)

include hF

/-- The actual inverse position differential factors through the actual
transition between two original charts on their true overlap. -/
theorem transition_factorization (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) :
    DifferentiableAt ℝ (q ∘ p.symm) z ∧
      fderiv ℝ (F.toFun ∘ p.symm) z =
        (fderiv ℝ (F.toFun ∘ q.symm) (q (p.symm z))).comp (fderiv ℝ (q ∘ p.symm) z) := by
  have hpin := hpi.contMDiffAt (p.open_target.mem_nhds hz)
  have hqsn := hqs.contMDiffAt (q.open_source.mem_nhds hzin)
  have hT : DifferentiableAt ℝ (q ∘ p.symm) z := (hqsn.comp z hpin).contDiffAt.differentiableAt (by simp)
  have ht := q.map_source hzin
  have hΨ : DifferentiableAt ℝ (F.toFun ∘ q.symm) (q (p.symm z)) :=
    ((hF.contMDiffAt.comp _ (hqi.contMDiffAt (q.open_target.mem_nhds ht))).contDiffAt).differentiableAt (by simp)
  have hN : ∀ᶠ w in 𝓝 z, p.symm w ∈ q.source :=
    hpin.continuousAt.preimage_mem_nhds (q.open_source.mem_nhds hzin)
  have heq : ((F.toFun ∘ q.symm) ∘ (q ∘ p.symm)) =ᶠ[𝓝 z] (F.toFun ∘ p.symm) := by
    filter_upwards [hN] with w hw
    simp only [Function.comp_apply,q.left_inv hw]
  exact ⟨hT,heq.fderiv_eq.symm.trans (fderiv_comp z hΨ hT)⟩

/-- Both actual first fundamental forms give the exact positive conformal
ratio for the transition, with no compatibility premise between charts. -/
theorem transition_metric (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    (kp kq : ℂ → ℝ) (hqpos : ∀ w ∈ q.target, 0 < kq w)
    (hpm : ∀ w ∈ p.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ p.symm) w u) (fderiv ℝ (F.toFun ∘ p.symm) w v) = kp w * inner ℝ u v)
    (hqm : ∀ w ∈ q.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ q.symm) w u) (fderiv ℝ (F.toFun ∘ q.symm) w v) = kq w * inner ℝ u v)
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) (u v : ℂ) :
    inner ℝ (fderiv ℝ (q ∘ p.symm) z u) (fderiv ℝ (q ∘ p.symm) z v) =
      (kp z / kq (q (p.symm z))) * inner ℝ u v := by
  have hd := (transition_factorization F hF p q hpi hqs hqi hz hzin).2
  have hm := hpm z hz u v
  rw [hd] at hm
  simp only [ContinuousLinearMap.comp_apply] at hm
  rw [hqm _ (q.map_source hzin)] at hm
  have hn := (hqpos _ (q.map_source hzin)).ne'
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using hm

/-- On the genuine overlap the transition is conformal and hence is either
complex differentiable or conjugate-complex differentiable at the point.
No orientation of the original manifold is silently imposed. -/
theorem transition_complex_or_conjugate (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    (kp kq : ℂ → ℝ) (hppos : ∀ w ∈ p.target, 0 < kp w) (hqpos : ∀ w ∈ q.target, 0 < kq w)
    (hpm : ∀ w ∈ p.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ p.symm) w u) (fderiv ℝ (F.toFun ∘ p.symm) w v) = kp w * inner ℝ u v)
    (hqm : ∀ w ∈ q.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ q.symm) w u) (fderiv ℝ (F.toFun ∘ q.symm) w v) = kq w * inner ℝ u v)
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) :
    ConformalAt (q ∘ p.symm) z ∧
      (DifferentiableAt ℂ (q ∘ p.symm) z ∨
        DifferentiableAt ℂ ((q ∘ p.symm) ∘ starRingEnd ℂ) (starRingEnd ℂ z)) ∧
      fderiv ℝ (q ∘ p.symm) z ≠ 0 := by
  have hc : ConformalAt (q ∘ p.symm) z := conformalAt_iff'.mpr
    ⟨kp z / kq (q (p.symm z)),div_pos (hppos z hz) (hqpos _ (q.map_source hzin)),
      transition_metric F hF p q hpi hqs hqi kp kq hqpos hpm hqm hz hzin⟩
  exact ⟨hc,conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hc⟩

end SteklovLean.OriginalConformalChartTransition
/-- info: 'SteklovLean.OriginalConformalChartTransition.transition_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalConformalChartTransition.transition_factorization
/-- info: 'SteklovLean.OriginalConformalChartTransition.transition_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalConformalChartTransition.transition_metric
/-- info: 'SteklovLean.OriginalConformalChartTransition.transition_complex_or_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalConformalChartTransition.transition_complex_or_conjugate
