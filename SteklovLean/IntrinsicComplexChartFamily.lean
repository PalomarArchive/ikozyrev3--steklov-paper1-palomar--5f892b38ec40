module

public import SteklovLean.IntrinsicConformalChartTransition
public import SteklovLean.ComplexPlaneChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicComplexChartFamily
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







def complexify (p : OpenPartialHomeomorph M (ℝ × ℝ)) : OpenPartialHomeomorph M ℂ :=
  p.trans ComplexPlaneChart.complexPlaneChart.symm

theorem source_eq (p : OpenPartialHomeomorph M (ℝ × ℝ)) :
    (complexify p).source = p.source := by simp [complexify,OpenPartialHomeomorph.trans_source]

theorem target_eq (p : OpenPartialHomeomorph M (ℝ × ℝ)) :
    (complexify p).target = Complex.equivRealProdCLM ⁻¹' p.target := by
  simp [complexify,OpenPartialHomeomorph.trans_target,ComplexPlaneChart.complexPlaneChart]

theorem smooth (p : OpenPartialHomeomorph M (ℝ × ℝ))
    (hp : ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ p p.source)
    (hi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target) :
    ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (complexify p) (complexify p).source ∧
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (complexify p).symm (complexify p).target := by
  constructor
  · rw [source_eq]
    intro x hx
    exact ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt).comp x
      (hp.contMDiffAt (p.open_source.mem_nhds hx))).contMDiffWithinAt
  · rw [target_eq]
    intro z hz
    exact ((hi.contMDiffAt (p.open_target.mem_nhds hz)).comp z
      (Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt

theorem inverse_derivative (p : OpenPartialHomeomorph M (ℝ × ℝ))
    (hi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target)
    {z : ℂ} (hz : z ∈ (complexify p).target) :
    mfderiv 𝓘(ℝ,ℂ) I (complexify p).symm z =
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm (Complex.equivRealProdCLM z)).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hz' : Complex.equivRealProdCLM z ∈ p.target := by rwa [target_eq] at hz
  have hpi := (hi.contMDiffAt (p.open_target.mem_nhds hz')).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ,ℂ) I (p.symm ∘ Complex.equivRealProdCLM) z = _
  have hlin : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) ∞ Complex.equivRealProdCLM z :=
    Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt
  rw [mfderiv_comp z hpi (hlin.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,Complex.equivRealProdCLM.hasFDerivAt.fderiv]
  rfl

theorem complex_dot (ξ η : ℂ) :
    (Complex.equivRealProdCLM ξ).1*(Complex.equivRealProdCLM η).1 +
      (Complex.equivRealProdCLM ξ).2*(Complex.equivRealProdCLM η).2 = inner ℝ ξ η := by
  change ξ.re*η.re+ξ.im*η.im = (η*starRingEnd ℂ ξ).re
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- True original intrinsic fiber metric is retained after actual target
complexification, with the standard real inner product on COMPLEX plane. -/
theorem metric (p : OpenPartialHomeomorph M (ℝ × ℝ))
    (hi : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ p.symm p.target) (κ : (ℝ × ℝ) → ℝ)
    (hm : ∀ w ∈ p.target, ∀ ξ η : ℝ × ℝ,
      metricOn I (p.symm w) (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm w ξ)
        (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm w η) = κ w * (ξ.1*η.1+ξ.2*η.2))
    {z : ℂ} (hz : z ∈ (complexify p).target) (ξ η : ℂ) :
    metricOn I ((complexify p).symm z)
      (mfderiv 𝓘(ℝ,ℂ) I (complexify p).symm z ξ)
      (mfderiv 𝓘(ℝ,ℂ) I (complexify p).symm z η) =
      κ (Complex.equivRealProdCLM z) * inner ℝ ξ η := by
  have hz' : Complex.equivRealProdCLM z ∈ p.target := by rwa [target_eq] at hz
  rw [inverse_derivative I p hi hz]
  change metricOn I (p.symm (Complex.equivRealProdCLM z))
    (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM ξ))
    (mfderiv 𝓘(ℝ,ℝ × ℝ) I p.symm (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM η)) = _
  exact (hm _ hz' _ _).trans (congrArg (fun r ↦ κ (Complex.equivRealProdCLM z)*r) (complex_dot ξ η))

/-- Complex-valued covering family constructed from the GIVEN smooth
intrinsic metric, with exact original fiber metric on actual inverse mfderivs. -/
theorem exists_complex_family [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
    ∃ (e : M → OpenPartialHomeomorph M ℂ) (κ : M → ℂ → ℝ),
      ∀ c : M, c ∈ (e c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (e c) (e c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (e c).symm (e c).target ∧
        ∀ z ∈ (e c).target, 0 < κ c z ∧ ∀ ξ η : ℂ,
          metricOn I ((e c).symm z)
            (mfderiv 𝓘(ℝ,ℂ) I (e c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I (e c).symm z η) = κ c z * inner ℝ ξ η := by
  obtain ⟨p,k,hdata,htrans,hmetric⟩ := IntrinsicConformalChartTransition.exists_chart_family (M := M) I b
  let e : M → OpenPartialHomeomorph M ℂ := fun c ↦ complexify (p c)
  let κ : M → ℂ → ℝ := fun c z ↦ k c (Complex.equivRealProdCLM z)
  refine ⟨e,κ,?_⟩
  intro c
  have hs := smooth I (p c) (hdata c).2.1 (hdata c).2.2.1
  refine ⟨?_,hs.1,hs.2,?_⟩
  · change c ∈ (complexify (p c)).source
    rw [source_eq]
    exact (hdata c).1
  · intro z hz
    have hz' : Complex.equivRealProdCLM z ∈ (p c).target := by rwa [target_eq] at hz
    refine ⟨((hdata c).2.2.2 _ hz').1,?_⟩
    intro ξ η
    exact metric I (p c) (hdata c).2.2.1 (k c)
      (fun w hw ↦ ((hdata c).2.2.2 w hw).2) hz ξ η

end SteklovLean.IntrinsicComplexChartFamily
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.source_eq
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.target_eq
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.smooth
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.inverse_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.inverse_derivative
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.complex_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.complex_dot
/-- info: 'SteklovLean.IntrinsicComplexChartFamily.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.metric

/-- info: 'SteklovLean.IntrinsicComplexChartFamily.exists_complex_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexChartFamily.exists_complex_family
