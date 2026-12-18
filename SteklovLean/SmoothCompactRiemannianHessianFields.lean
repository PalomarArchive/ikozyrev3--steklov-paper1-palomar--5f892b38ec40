module

public import SteklovLean.SmoothCompactConnectionCompatibleWeakW22
public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.RiemannianHessianSymmetry
public import SteklovLean.BilinearHilbertSchmidt
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
# Smooth scalar fields in the intrinsic metric-compatible weak carrier

This module assembles the genuine Hessian of the intrinsic Levi--Civita
connection into `RiemannianCompatibleWeakW22`.  Both the weighted constructor
and its compact-support specialization are independent of an immersion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.SmoothCompactRiemannianHessianFields

open ClosableManifold InvariantWeakW22 InvariantWeakLimitCarrier
open SmoothCompactConnectionCompatibleWeakW22 SecondOrderPre
open WeakCorrectedHessianGluing

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

/-- The scalar covariant two-tensor obtained by lowering the output index of
the intrinsic Levi--Civita Hessian. -/
def intrinsicHessianField (f : M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  (innerSL ℝ).comp
    (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I) f p)

@[simp] theorem intrinsicHessianField_apply (f : M → ℝ) (p : M)
    (v w : TangentSpace I p) :
    intrinsicHessianField I f p v w = inner ℝ
      (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
        f p v) w := rfl

/-- For a `C²` scalar, the conventional lowered Hessian agrees with the
input-flipped field used by the ordered chart formula. -/
theorem intrinsicHessianField_eq_chartField {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    intrinsicHessianField I f = RiemannianChartHessian.hessianField I f := by
  funext p
  ext v w
  rw [intrinsicHessianField_apply, RiemannianChartHessian.hessianField_apply]
  exact RiemannianHessianSymmetry.inner_hessian_symm I hf p v w

/-- Every chart coefficient of the genuine intrinsic Hessian is measurable
on its weighted weak-atlas patch. -/
theorem hessianCoeff_aestronglyMeasurable (rho : M → ℝ) (delta : ℝ)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (n : ℕ) (i j : Fin 2) :
    AEStronglyMeasurable
      ((SmoothCompactConnectionCompatibleWeakW22.raw I b
        (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f)).hessianCoeff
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
        (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
          f p (frame i p))) (A.patch n) :=
    CovariantHessian.hessian_continuousOn_apply_of_continuous_section I
      (RiemannianLeviCivita.connection (M := M) I)
      (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I)
      (ContGrad.contMDiff_grad_of_contMDiff_two I hf) (hframe i)
  have hscalar : ContinuousOn
      (fun p : M ↦ inner ℝ
        (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
          f p (frame i p)) (frame j p)) (A.patch n) :=
    ContinuousOn.inner_bundle hhess (hframe j)
  apply hscalar.aestronglyMeasurable (A.patch_measurable n) |>.congr
  filter_upwards with p
  rfl

/-- Lowering the output index does not change the intrinsic pointwise
Hilbert--Schmidt density. -/
theorem invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I) (f : M → ℝ) :
    invariantHessianNorm I hE
        (SmoothCompactConnectionCompatibleWeakW22.raw I b
          (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f)) =
      hessianHilbertSchmidtNorm I hE
        (RiemannianLeviCivita.connection (M := M) I) f := by
  funext p
  unfold invariantHessianNorm
  rw [intrinsicHessianHilbertSchmidtNorm_eq_frame (I := I) hE _ p
    (pointwiseOrthonormalBasisFin2 I hE p)]
  unfold SmoothCompactConnectionCompatibleWeakW22.raw
    ConnectionCompatibleWeakW22.rawFromFields intrinsicHessianField
    hessianHilbertSchmidtNorm CovariantHessian.hessianFrameNorm
    CovariantHessian.hessianFrameSq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ j, inner ℝ
      (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I) f p
        (pointwiseOrthonormalBasisFin2 I hE p i))
      (pointwiseOrthonormalBasisFin2 I hE p j) ^ 2) = _
  exact (pointwiseOrthonormalBasisFin2 I hE p).sum_sq_inner_left _

/-- A compactly supported `C²` scalar has the invariant weighted Hessian slot
required by the intrinsic compatible carrier. -/
theorem invariantHessianNorm_memLp_of_smoothCompact (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f) :
    MemLp
      (invariantHessianNorm I hE
        (SmoothCompactConnectionCompatibleWeakW22.raw I b
          (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f)))
      2 (MS.mu2 I mu b rho delta) := by
  rw [invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm I b hE A f]
  exact (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I mu b rho delta hE (RiemannianLeviCivita.connection (M := M) I) f).mp
      (strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport I mu b rho delta
        (RiemannianLeviCivita.connection (M := M) I) hE
        (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I)
        hf hfsupp hrho hrhop).data.memHessian

/-- The canonical raw intrinsic coefficients equal the ordered classical
second derivative on every weak test domain. -/
theorem rawSecondChartReading_eq_classicalSecond
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ∀ n i j z, z ∈ InvariantWeakW22.WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I
          (SmoothCompactConnectionCompatibleWeakW22.raw I b
            (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f))
          n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i))
          z (b j) := by
  rw [intrinsicHessianField_eq_chartField I hf]
  exact RiemannianChartHessian.rawSecondChartReading_eq_classicalSecond I b A hf

set_option linter.style.haveILetI false in
/-- A globally `C²` scalar with finite weighted value, gradient and Hessian
slots defines an intrinsic compatible weak `W²,²` representative. -/
def ofSmoothWeighted (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hvalue : MemLp f 2 (MS.mu0 I mu b rho delta))
    (hgradient : MemLp
      (InvariantWeakW22.invariantGradientNorm I
        (SmoothCompactConnectionCompatibleWeakW22.raw I b
          (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f)))
      2 (MS.mu1 I mu b rho delta))
    (hhessian : MemLp
      (InvariantWeakW22.invariantHessianNorm I hE
        (SmoothCompactConnectionCompatibleWeakW22.raw I b
          (RiemannianChartHessian.coefficients I) A f (intrinsicHessianField I f)))
      2 (MS.mu2 I mu b rho delta)) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22 I mu b rho delta hE A := by
  apply SmoothCompactConnectionCompatibleWeakW22.ofSmoothFields I mu b rho delta hE
    (RiemannianChartHessian.coefficients I) A f hf (intrinsicHessianField I f)
  · intro p v w
    exact RiemannianHessianSymmetry.inner_hessian_symm I hf p v w
  · exact hessianCoeff_aestronglyMeasurable I mu b rho delta A hf
  · exact hvalue
  · exact hgradient
  · exact hhessian
  · exact rawSecondChartReading_eq_classicalSecond I b A hf

set_option linter.style.haveILetI false in
/-- Every compactly supported `C²` scalar defines an element of the intrinsic
metric-compatible weak `W²,²` carrier. -/
def ofSmoothCompact (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hfsupp : HasCompactSupport f) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22 I mu b rho delta hE A := by
  apply SmoothCompactConnectionCompatibleWeakW22.ofSmoothCompactFields I mu b rho delta hE
    hrho hrhop (RiemannianChartHessian.coefficients I) A f hf hfsupp
    (intrinsicHessianField I f)
  · intro p v w
    exact RiemannianHessianSymmetry.inner_hessian_symm I hf p v w
  · exact hessianCoeff_aestronglyMeasurable I mu b rho delta A hf
  · exact invariantHessianNorm_memLp_of_smoothCompact I mu b rho delta hE hrho hrhop
      A hf hfsupp
  · exact rawSecondChartReading_eq_classicalSecond I b A hf

end SteklovLean.SmoothCompactRiemannianHessianFields

section AxiomCheck

/-- info: 'SteklovLean.SmoothCompactRiemannianHessianFields.ofSmoothWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactRiemannianHessianFields.ofSmoothWeighted

/-- info: 'SteklovLean.SmoothCompactRiemannianHessianFields.ofSmoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactRiemannianHessianFields.ofSmoothCompact

end AxiomCheck
