module

public import SteklovLean.SmoothCompactCompatibleWeakW22
public import SteklovLean.ClassicalChartMetricHessian
public import SteklovLean.BilinearHilbertSchmidt
public import SteklovLean.ScalarInducedHessianSymmetry

@[expose] public section

/-!
# The induced Hessian fields of a smooth compact scalar

This module discharges the analytic Hessian-field obligations in
`SmoothCompactCompatibleWeakW22.ofSmoothCompactFields` for the genuine covariant Hessian of a
compactly supported `C²` scalar.  The symmetry obligation is deliberately kept separate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.SmoothCompactInducedHessianFields

open ImmersionCoordinates ImmersionLeviCivita ClosableManifold ClassicalWeakChartDerivative
open InvariantWeakW22 InvariantWeakLimitCarrier
open SmoothCompactCompatibleWeakW22 SecondOrderPre WeakCorrectedHessianGluing

section ArbitraryMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

/-- The scalar covariant two-tensor obtained by lowering the output index of the genuine
induced covariant Hessian. -/
def inducedHessianField (F : C2Immersion (M := M) I) (f : M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  (innerSL ℝ).comp (CovariantHessian.hessian I (inducedLeviConnection F) f p)

@[simp] theorem inducedHessianField_apply (F : C2Immersion (M := M) I) (f : M → ℝ)
    (p : M) (v w : TangentSpace I p) :
    inducedHessianField I F f p v w =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p v) w := rfl

/-- Every stored chart coefficient of the genuine induced Hessian field is measurable on its
weighted weak-atlas patch. -/
theorem hessianCoeff_aestronglyMeasurable (rho : M → ℝ) (delta : ℝ)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) (n : ℕ) (i j : Fin 2) :
    AEStronglyMeasurable
      ((SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)).hessianCoeff
        n i j)
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)) := by
  let frame (k : Fin 2) (p : M) := chartFrameFib I (A.centres n) p (b k)
  have hframe (k : Fin 2) : ContinuousOn
      (fun p : M ↦ TotalSpace.mk' E p (frame k p)) (A.patch n) := by
    have hbase := continuousOn_mk_chartFrame I (A.centres n) (b k)
    let e := extChartAt I (A.centres n)
    have hcomp := (hbase.comp (continuousOn_extChartAt (A.centres n)) e.mapsTo).mono
      (A.patch_subset_source n)
    refine hcomp.congr ?_
    intro p hp
    simp only [Function.comp_apply, frame]
    rw [e.left_inv (A.patch_subset_source n hp)]
  have hhess : ContinuousOn
      (fun p : M ↦ TotalSpace.mk' E p
        (CovariantHessian.hessian I (inducedLeviConnection F) f p (frame i p)))
      (A.patch n) :=
    CovariantHessian.hessian_continuousOn_apply_of_continuous_section I
      (inducedLeviConnection F) (inducedLeviConnection_contMDiff_zero F)
      (ContGrad.contMDiff_grad_of_contMDiff_two I hf) (hframe i)
  have hscalar : ContinuousOn
      (fun p : M ↦ inner ℝ
        (CovariantHessian.hessian I (inducedLeviConnection F) f p (frame i p)) (frame j p))
      (A.patch n) :=
    ContinuousOn.inner_bundle hhess (hframe j)
  apply hscalar.aestronglyMeasurable (A.patch_measurable n) |>.congr
  filter_upwards with p
  rfl

/-- Lowering the output index of the covariant Hessian does not change its pointwise
Hilbert--Schmidt density. -/
theorem invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2) (F : C2Immersion (M := M) I)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I) (f : M → ℝ) :
    invariantHessianNorm I hE
        (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)) =
      hessianHilbertSchmidtNorm I hE (inducedLeviConnection F) f := by
  funext p
  unfold invariantHessianNorm
  rw [intrinsicHessianHilbertSchmidtNorm_eq_frame (I := I) hE _ p
    (pointwiseOrthonormalBasisFin2 I hE p)]
  unfold SmoothCompactCompatibleWeakW22.raw InvariantWeakLimitCarrier.rawFromFields
    inducedHessianField hessianHilbertSchmidtNorm CovariantHessian.hessianFrameNorm
    CovariantHessian.hessianFrameSq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ j, inner ℝ
      (CovariantHessian.hessian I (inducedLeviConnection F) f p
        (pointwiseOrthonormalBasisFin2 I hE p i))
      (pointwiseOrthonormalBasisFin2 I hE p j) ^ 2) = _
  exact (pointwiseOrthonormalBasisFin2 I hE p).sum_sq_inner_left _

/-- Compactly supported `C²` scalars have the invariant weighted `L²` Hessian slot required by
the compatible weak carrier. -/
theorem invariantHessianNorm_memLp_of_smoothCompact (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) (hfsupp : HasCompactSupport f) :
    MemLp
      (invariantHessianNorm I hE
        (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)))
      2 (MS.mu2 I mu b rho delta) := by
  rw [invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm I b hE F A f]
  exact (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I mu b rho delta hE (inducedLeviConnection F) f).mp
      (strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport I mu b rho delta
        (inducedLeviConnection F) hE (inducedLeviConnection_contMDiff_zero F)
        hf hfsupp hrho hrhop).data.memHessian

end ArbitraryMetric

end SteklovLean.SmoothCompactInducedHessianFields

namespace SteklovLean.SmoothCompactInducedHessianFields

open ImmersionCoordinates ImmersionLeviCivita ClosableManifold ClassicalWeakChartDerivative
open InvariantWeakW22 InvariantWeakLimitCarrier
open SmoothCompactCompatibleWeakW22 SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (b : Basis (Fin 2) ℝ E)

/-- On every weak test domain, the canonical raw coefficient formed from the actual induced
Hessian is exactly the ordered classical second derivative of the chart representative. -/
theorem rawSecondChartReading_eq_classicalSecond
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∀ n i j z, z ∈ InvariantWeakW22.WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I
          (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)) n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i)) z (b j) := by
  intro g instMetric
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro n i j z hz
  let c := A.centres n
  let e := extChartAt I c
  let p := e.symm z
  have hzU : z ∈ chartU I c :=
    CompactChartL2Transport.testDomain_subset_chartU I A n hz
  have hzT : z ∈ e.target := chartU_subset_target I c hzU
  have hpSource : p ∈ e.source := e.map_target hzT
  have hpChart : p ∈ (chartAt H c).source := by
    rw [← extChartAt_source I c]
    exact hpSource
  have hright : e p = z := e.right_inv hzT
  have hy : e p ∈ chartU I c := by rwa [hright]
  let Xi := chartFrameFib I c p (b i)
  let Xj := chartFrameFib I c p (b j)
  have hcomponent := ClassicalChartMetricHessian.component F c isOpen_univ hf.contMDiffOn p
    hpChart (mem_univ p) hy (b i) (b j)
  dsimp only at hcomponent
  have hsym : inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p Xi) Xj =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p Xj) Xi := by
    exact ScalarInducedHessianSymmetry.inner_hessian_symm F hf p Xi Xj
  let Gamma := InducedLeviChristoffelTransition.inducedLeviChristoffel F c p (b i) (b j)
  have hfirst := fderiv_chartRep_reading I c isOpen_univ
    (hf.of_le (by norm_num)).contMDiffOn (y := e p) ⟨hy, mem_univ p⟩ Gamma
  rw [hright] at hcomponent hfirst
  have hfirst' : fderiv ℝ (chartRep I c f) z Gamma =
      mvfderiv I f p (chartFrameFib I c p Gamma) := by
    simpa only [p, e, chartFrameFib] using hfirst
  simp only [Xi, Xj, InducedLeviChristoffelTransition.chartConstantField] at hcomponent
  unfold rawSecondChartReading SmoothCompactCompatibleWeakW22.raw
    InvariantWeakLimitCarrier.rawFromFields inducedHessianField
  change inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p Xi) Xj +
      mvfderiv I f p (chartFrameFib I c p Gamma) = _
  rw [hsym, ← hfirst']
  linarith

set_option linter.style.haveILetI false in
/-- Every globally `C²` scalar whose actual value, gradient and induced
Hessian have finite weighted slots defines a genuine compatible weak
`W²²` representative. This isolates noncompact geometric applications to
the three invariant `MemLp` estimates. -/
def ofSmoothWeighted (mu : Measure E) [mu.IsAddHaarMeasure]
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    MemLp f 2 (MS.mu0 I mu b rho delta) →
    MemLp
      (InvariantWeakW22.invariantGradientNorm I
        (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)))
      2 (MS.mu1 I mu b rho delta) →
    MemLp
      (InvariantWeakW22.invariantHessianNorm I hE
        (SmoothCompactCompatibleWeakW22.raw I b F A f (inducedHessianField I F f)))
      2 (MS.mu2 I mu b rho delta) →
    LeviCompatibleWeakW22.CompatibleWeakW22 I b F A mu rho delta hE := by
  intro g instMetric instContinuous hvalue hgradient hhessian
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  apply SmoothCompactCompatibleWeakW22.ofSmoothFields I mu b rho delta hE
    F A f hf (inducedHessianField I F f)
  · intro p v w
    exact ScalarInducedHessianSymmetry.inner_hessian_symm F hf p v w
  · exact hessianCoeff_aestronglyMeasurable I mu b rho delta F A hf
  · exact hvalue
  · exact hgradient
  · exact hhessian
  · exact rawSecondChartReading_eq_classicalSecond I b F A hf

set_option linter.style.haveILetI false in
/-- Every compactly supported `C²` scalar on the actual immersed surface defines an element of
the genuine Levi-compatible weak `W²²` carrier.  Its stored corrected tensor is exactly the
induced covariant Hessian with its output index lowered by the induced metric. -/
def ofSmoothCompact (mu : Measure E) [mu.IsAddHaarMeasure]
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (hfsupp : HasCompactSupport f) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LeviCompatibleWeakW22.CompatibleWeakW22 I b F A mu rho delta hE := by
  intro g instMetric instContinuous
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  apply SmoothCompactCompatibleWeakW22.ofSmoothCompactFields I mu b rho delta hE hrho hrhop
    F A f hf hfsupp (inducedHessianField I F f)
  · intro p v w
    exact ScalarInducedHessianSymmetry.inner_hessian_symm F hf p v w
  · exact hessianCoeff_aestronglyMeasurable I mu b rho delta F A hf
  · exact invariantHessianNorm_memLp_of_smoothCompact I mu b rho delta hE hrho hrhop
      F A hf hfsupp
  · exact rawSecondChartReading_eq_classicalSecond I b F A hf

end SteklovLean.SmoothCompactInducedHessianFields

section AxiomCheck

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.hessianCoeff_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.hessianCoeff_aestronglyMeasurable

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.invariantHessianNorm_memLp_of_smoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.invariantHessianNorm_memLp_of_smoothCompact

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.rawSecondChartReading_eq_classicalSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.rawSecondChartReading_eq_classicalSecond

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.ofSmoothWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.ofSmoothWeighted

/-- info: 'SteklovLean.SmoothCompactInducedHessianFields.ofSmoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianFields.ofSmoothCompact

end AxiomCheck
