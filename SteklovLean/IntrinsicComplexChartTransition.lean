module

public import SteklovLean.IntrinsicComplexChartFamily
public import SteklovLean.ConnectedConformalOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicComplexChartTransition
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






theorem transition_factorization (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) :
    DifferentiableAt ℝ (q ∘ p.symm) z ∧
      mfderiv 𝓘(ℝ,ℂ) I p.symm z =
        (mfderiv 𝓘(ℝ,ℂ) I q.symm (q (p.symm z))).comp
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

theorem transition_metric (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    (kp kq : ℂ → ℝ) (hqpos : ∀ w ∈ q.target, 0 < kq w)
    (hpm : ∀ w ∈ p.target, ∀ ξ η : ℂ,
      metricOn I (p.symm w) (mfderiv 𝓘(ℝ,ℂ) I p.symm w ξ)
        (mfderiv 𝓘(ℝ,ℂ) I p.symm w η) = kp w * (inner ℝ ξ η))
    (hqm : ∀ w ∈ q.target, ∀ ξ η : ℂ,
      metricOn I (q.symm w) (mfderiv 𝓘(ℝ,ℂ) I q.symm w ξ)
        (mfderiv 𝓘(ℝ,ℂ) I q.symm w η) = kq w * (inner ℝ ξ η))
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) (ξ η : ℂ) :
    inner ℝ (fderiv ℝ (q ∘ p.symm) z ξ) (fderiv ℝ (q ∘ p.symm) z η) =
      (kp z / kq (q (p.symm z))) * inner ℝ ξ η := by
  have hd := (transition_factorization I p q hpi hqs hqi hz hzin).2
  have hm := hpm z hz ξ η
  rw [hd] at hm
  change metricOn I (p.symm z)
    (mfderiv 𝓘(ℝ,ℂ) I q.symm (q (p.symm z)) (fderiv ℝ (q ∘ p.symm) z ξ))
    (mfderiv 𝓘(ℝ,ℂ) I q.symm (q (p.symm z)) (fderiv ℝ (q ∘ p.symm) z η)) =
    kp z * inner ℝ ξ η at hm
  have hqm' := hqm _ (q.map_source hzin)
    (fderiv ℝ (q ∘ p.symm) z ξ) (fderiv ℝ (q ∘ p.symm) z η)
  rw [q.left_inv hzin] at hqm'
  have hscalar : kq (q (p.symm z)) *
      inner ℝ (fderiv ℝ (q ∘ p.symm) z ξ) (fderiv ℝ (q ∘ p.symm) z η) =
      kp z * inner ℝ ξ η := hqm'.symm.trans hm
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (hqpos _ (q.map_source hzin)).ne').mpr
  simpa only [mul_comm] using hscalar

theorem transition_smooth (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source) :
    ContDiffOn ℝ ∞ (p.symm.trans q) (p.symm.trans q).source := by
  intro z hz
  have hp := hpi.contMDiffAt (p.open_target.mem_nhds hz.1)
  have hq := hqs.contMDiffAt (q.open_source.mem_nhds hz.2)
  exact ((hq.comp z hp).contDiffAt).contDiffWithinAt

theorem transition_complex_or_conjugate (p q : OpenPartialHomeomorph M ℂ)
    (hpi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (hqs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target)
    (kp kq : ℂ → ℝ) (hppos : ∀ w ∈ p.target, 0 < kp w) (hqpos : ∀ w ∈ q.target, 0 < kq w)
    (hpm : ∀ w ∈ p.target, ∀ ξ η : ℂ,
      metricOn I (p.symm w) (mfderiv 𝓘(ℝ,ℂ) I p.symm w ξ)
        (mfderiv 𝓘(ℝ,ℂ) I p.symm w η) = kp w * (inner ℝ ξ η))
    (hqm : ∀ w ∈ q.target, ∀ ξ η : ℂ,
      metricOn I (q.symm w) (mfderiv 𝓘(ℝ,ℂ) I q.symm w ξ)
        (mfderiv 𝓘(ℝ,ℂ) I q.symm w η) = kq w * (inner ℝ ξ η))
    {z : ℂ} (hz : z ∈ p.target) (hzin : p.symm z ∈ q.source) :
    ConformalAt (q ∘ p.symm) z ∧
      (DifferentiableAt ℂ (q ∘ p.symm) z ∨
        DifferentiableAt ℂ ((q ∘ p.symm) ∘ starRingEnd ℂ) (starRingEnd ℂ z)) ∧
      fderiv ℝ (q ∘ p.symm) z ≠ 0 := by
  have hc : ConformalAt (q ∘ p.symm) z := conformalAt_iff'.mpr
    ⟨kp z / kq (q (p.symm z)),div_pos (hppos z hz) (hqpos _ (q.map_source hzin)),
      transition_metric I p q hpi hqs hqi kp kq hqpos hpm hqm hz hzin⟩
  exact ⟨hc,conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hc⟩

/-- Original smooth intrinsic metric constructs a covering complex family
with actual conformal transitions and one analytic orientation on EACH
connected open overlap piece. No oriented atlas is assumed. -/
theorem exists_compatible_family [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
    ∃ (e : M → OpenPartialHomeomorph M ℂ) (κ : M → ℂ → ℝ),
      (∀ c : M, c ∈ (e c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (e c) (e c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (e c).symm (e c).target ∧
        ∀ z ∈ (e c).target, 0 < κ c z ∧ ∀ ξ η : ℂ,
          metricOn I ((e c).symm z)
            (mfderiv 𝓘(ℝ,ℂ) I (e c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I (e c).symm z η) = κ c z * inner ℝ ξ η) ∧
      (∀ p q : M, ∀ z ∈ ((e p).symm.trans (e q)).source,
        ConformalAt ((e q) ∘ (e p).symm) z ∧
        (DifferentiableAt ℂ ((e q) ∘ (e p).symm) z ∨
          DifferentiableAt ℂ (((e q) ∘ (e p).symm) ∘ starRingEnd ℂ) (starRingEnd ℂ z)) ∧
        fderiv ℝ ((e q) ∘ (e p).symm) z ≠ 0) ∧
      (∀ p q : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
        V ⊆ ((e p).symm.trans (e q)).source →
        AnalyticOnNhd ℂ ((e q) ∘ (e p).symm) V ∨
          AnalyticOnNhd ℂ (((e q) ∘ (e p).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) := by
  obtain ⟨e,κ,hdata⟩ := IntrinsicComplexChartFamily.exists_complex_family (M := M) I b
  have hpoint (p q : M) (z : ℂ) (hz : z ∈ ((e p).symm.trans (e q)).source) :
      ConformalAt ((e q) ∘ (e p).symm) z ∧
      (DifferentiableAt ℂ ((e q) ∘ (e p).symm) z ∨
        DifferentiableAt ℂ (((e q) ∘ (e p).symm) ∘ starRingEnd ℂ) (starRingEnd ℂ z)) ∧
      fderiv ℝ ((e q) ∘ (e p).symm) z ≠ 0 :=
    transition_complex_or_conjugate I (e p) (e q) (hdata p).2.2.1 (hdata q).2.1 (hdata q).2.2.1
      (κ p) (κ q) (fun w hw ↦ ((hdata p).2.2.2 w hw).1)
      (fun w hw ↦ ((hdata q).2.2.2 w hw).1)
      (fun w hw ↦ ((hdata p).2.2.2 w hw).2)
      (fun w hw ↦ ((hdata q).2.2.2 w hw).2) hz.1 hz.2
  refine ⟨e,κ,hdata,hpoint,?_⟩
  intro p q V hV hc hsub
  have hs := transition_smooth I (e p) (e q) (hdata p).2.2.1 (hdata q).2.1
  exact ConnectedConformalOrientation.analytic_or_conjugate _ hV hc
    ((hs.mono hsub).of_le (by simp)) (fun z hz ↦ (hpoint p q z (hsub hz)).1)

end SteklovLean.IntrinsicComplexChartTransition
/-- info: 'SteklovLean.IntrinsicComplexChartTransition.transition_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartTransition.transition_factorization
/-- info: 'SteklovLean.IntrinsicComplexChartTransition.transition_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartTransition.transition_metric
/-- info: 'SteklovLean.IntrinsicComplexChartTransition.transition_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartTransition.transition_smooth
/-- info: 'SteklovLean.IntrinsicComplexChartTransition.transition_complex_or_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartTransition.transition_complex_or_conjugate

/-- info: 'SteklovLean.IntrinsicComplexChartTransition.exists_compatible_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartTransition.exists_compatible_family
