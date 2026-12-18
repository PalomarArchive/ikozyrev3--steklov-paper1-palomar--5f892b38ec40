module

public import SteklovLean.RiemannianLeviCivita
public import SteklovLean.C2ChartScalarDerivatives
public import SteklovLean.MetricHessianDirectional
public import SteklovLean.ConnectionCompatibleWeakW22

@[expose] public section

/-!
# Intrinsic Levi--Civita Hessian in chart coordinates

This file gives the smooth coordinate identity for the intrinsic connection.
It first uses the actual bundled chart Christoffel field.  Identification of
that field with the explicit Gram-matrix formula in
`RiemannianMetricChristoffel` is kept as the next, purely metric, step.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.RiemannianChartHessian

open ClosableManifold ClassicalWeakChartDerivative
open InducedLeviChristoffelTransition

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Actual chart coefficients of the intrinsic Levi--Civita connection. -/
def coefficients : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M) :=
  fun centre p v w ↦ chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
    centre p v w

/-- Torsion freedom makes the actual chart coefficient symmetric in its two
model-vector inputs on the chart source. -/
theorem coefficients_symm (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (v w : E) :
    coefficients I centre p v w = coefficients I centre p w v := by
  let cov := RiemannianLeviCivita.connection (M := M) I
  let X := chartConstantField (I := I) centre v
  let Y := chartConstantField (I := I) centre w
  have hX := chartConstantField_mdifferentiableAt (I := I) centre p v hp
  have hY := chartConstantField_mdifferentiableAt (I := I) centre p w hp
  have ht : cov.torsion p (X p) (Y p) = 0 := by
    rw [RiemannianLeviCivita.connection_torsion_eq_zero (M := M) I]
    rfl
  rw [CovariantDerivative.torsion_apply cov hX hY] at ht
  have hflat := ChartConnection.flatOnTrivialization_torsion_eq_zero
    I centre p X Y hX hY hp
  have hdiff :
      cov Y p (X p) - ChartConnection.flatOnTrivialization I centre Y p (X p) =
        cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p) := by
    rw [← hflat] at ht
    calc
      cov Y p (X p) - ChartConnection.flatOnTrivialization I centre Y p (X p) =
          (cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I centre Y p (X p) -
              ChartConnection.flatOnTrivialization I centre X p (Y p))) +
            (cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p)) := by
        abel
      _ = 0 + (cov X p (Y p) -
          ChartConnection.flatOnTrivialization I centre X p (Y p)) := by
        rw [show cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I centre Y p (X p) -
              ChartConnection.flatOnTrivialization I centre X p (Y p)) = 0 by
          simpa only [X, Y] using ht]
      _ = cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p) :=
        zero_add _
  unfold coefficients
  rw [chartChristoffel_apply, chartChristoffel_apply]
  have hsv : (trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p v = X p :=
    (DFunLike.congr_fun (chartFrame_eq_symmL I hp) v).symm
  have hsw : (trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p w = Y p :=
    (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hsv, hsw]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H centre).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I centre) hp hY,
    IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H centre).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I centre) hp hX]
  exact congrArg
    ((trivializationAt E (TangentSpace I (M := M)) centre).continuousLinearMapAt ℝ p) hdiff

/-- The actual intrinsic Christoffel reading on two basis vectors is
continuous on the full chart source. -/
theorem continuousOn_coefficients_apply (centre : M) (i j : Fin 2) :
    ContinuousOn (fun p ↦ coefficients I centre p (b i) (b j))
      (chartAt H centre).source := by
  let tau := trivializationAt E (TangentSpace I (M := M)) centre
  have hfield : ContinuousOn (fun p ↦
      (⟨p, chartFrameFib I centre p (coefficients I centre p (b i) (b j))⟩ :
        TangentBundle I M)) (chartAt H centre).source :=
    InducedLeviCoefficientBounds.continuousOn_chartFrame_christoffel I
      (RiemannianLeviCivita.connection (M := M) I)
      (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I) b centre i j
  have hcoords := (tau.continuousOn.comp hfield (fun _ hp ↦ hp)).snd
  apply hcoords.congr
  intro p hp
  dsimp only [Function.comp_def]
  have hframe (z : E) : chartFrameFib I centre p z = tau.symmL ℝ p z :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
  rw [hframe, ← tau.continuousLinearMapAt_apply_of_mem ℝ hp,
    tau.continuousLinearMapAt_symmL hp]

/-- Every actual basis Christoffel coefficient has a uniform norm bound on a
compact subset of its chart source. -/
theorem exists_coefficients_apply_bound (centre : M) (i j : Fin 2)
    {K : Set M} (hK : IsCompact K) (hKS : K ⊆ (chartAt H centre).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      ‖coefficients I centre p (b i) (b j)‖ ≤ C := by
  have hc := (continuousOn_coefficients_apply I b centre i j).mono hKS
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun p hp ↦ (hC p hp).trans (le_max_left _ _)⟩

/-- The lowered intrinsic Hessian, with the input order matching ordered
coordinate differentiation. -/
def hessianField (f : M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  ((innerSL ℝ).comp
    (CovariantHessian.hessian I
      (RiemannianLeviCivita.connection (M := M) I) f p)).flip

@[simp] theorem hessianField_apply (f : M → ℝ) (p : M)
    (v w : TangentSpace I p) :
    hessianField I f p v w = inner ℝ
      (CovariantHessian.hessian I
        (RiemannianLeviCivita.connection (M := M) I) f p w) v := rfl

/-- The corrected ordered chart derivative is the genuine intrinsic metric
Hessian.  This is the desired `d²f - Γ·df` identity for the actual bundled
Levi--Civita connection. -/
theorem component (centre : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f S) (p : M)
    (hp : p ∈ (chartAt H centre).source) (hpS : p ∈ S)
    (hy : extChartAt I centre p ∈ chartU I centre) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I centre f) y v)
        (extChartAt I centre p) w -
      fderiv ℝ (chartRep I centre f) (extChartAt I centre p)
        (coefficients I centre p v w) =
      hessianField I f p (chartConstantField (I := I) centre v p)
        (chartConstantField (I := I) centre w p) := by
  have hg := (LocalMetricGradient.grad_contMDiffAt I hS hf hpS).mdifferentiableAt one_ne_zero
  rw [hessianField_apply, MetricHessianDirectional.inner_hessian_eq I
    (RiemannianLeviCivita.connection (M := M) I)
    (RiemannianLeviCivita.connection_metric (M := M) I) f
    (chartConstantField (I := I) centre w)
    (chartConstantField (I := I) centre v) p
    (chartConstantField_mdifferentiableAt centre p w hp)
    (chartConstantField_mdifferentiableAt centre p v hp) hg,
    C2ChartScalarDerivatives.second I centre hS hf p hp hpS hy w v]
  congr 1
  have hps : p ∈ (extChartAt I centre).source := by
    simpa only [extChartAt_source] using hp
  have hleft := (extChartAt I centre).left_inv hps
  have hpS' : (extChartAt I centre).symm (extChartAt I centre p) ∈ S := by
    rwa [hleft]
  have hyS : extChartAt I centre p ∈ modelDomain I centre S := ⟨hy, hpS'⟩
  rw [coefficients_symm I centre p hp v w]
  have hd := fderiv_chartRep_reading I centre hS (hf.of_le (by norm_num)) hyS
    (coefficients I centre p w v)
  rw [hleft] at hd
  rw [hd]
  apply congrArg (fun X : TangentSpace I p ↦ mvfderiv I f p X)
  change chartFrame I centre p
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
        centre p w v) = _
  rw [chartChristoffel_apply_eq_connection _ centre p w v hp,
    chartFrame_eq_symmL I hp]
  let tau := trivializationAt E (TangentSpace I (M := M)) centre
  let Z : TangentSpace I p :=
    (RiemannianLeviCivita.connection (M := M) I)
      (chartConstantField (I := I) centre v) p (tau.symmL ℝ p w)
  change tau.symmL ℝ p (tau.continuousLinearMapAt ℝ p Z) =
    (RiemannianLeviCivita.connection (M := M) I)
      (chartConstantField (I := I) centre v) p
        (chartConstantField (I := I) centre w p)
  calc
    tau.symmL ℝ p (tau.continuousLinearMapAt ℝ p Z) = Z :=
      tau.symmL_continuousLinearMapAt hp Z
    _ = _ := congrArg
      ((RiemannianLeviCivita.connection (M := M) I)
        (chartConstantField (I := I) centre v) p)
      ((DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm)

/-- For a globally `C²` scalar, the raw second slot assembled from its
intrinsic differential and Levi--Civita Hessian is exactly the ordered
classical second derivative of the chart representative. -/
theorem rawSecondChartReading_eq_classicalSecond
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ∀ n i j z, z ∈ InvariantWeakW22.WeakW22Atlas.testDomain I A n →
      InvariantWeakW22.rawSecondChartReading I
          (ConnectionCompatibleWeakW22.rawFromFields I b (coefficients I) A
            f (fun p ↦ mvfderiv I f p) (hessianField I f)) n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i))
          z (b j) := by
  intro n i j z hz
  let centre := A.centres n
  let e := extChartAt I centre
  let p := e.symm z
  have hzU : z ∈ chartU I centre :=
    CompactChartL2Transport.testDomain_subset_chartU I A n hz
  have hzT : z ∈ e.target := chartU_subset_target I centre hzU
  have hpSource : p ∈ e.source := e.map_target hzT
  have hpChart : p ∈ (chartAt H centre).source := by
    rw [← extChartAt_source I centre]
    exact hpSource
  have hright : e p = z := e.right_inv hzT
  have hy : e p ∈ chartU I centre := by rwa [hright]
  have hcomponent := component I centre isOpen_univ hf.contMDiffOn p hpChart
    (mem_univ p) hy (b i) (b j)
  rw [hright] at hcomponent
  let Gamma := coefficients I centre p (b i) (b j)
  have hfirst := fderiv_chartRep_reading I centre isOpen_univ
    (hf.of_le (by norm_num)).contMDiffOn (y := e p) ⟨hy, mem_univ p⟩ Gamma
  rw [hright] at hfirst
  have hfirst' : fderiv ℝ (chartRep I centre f) z Gamma =
      mvfderiv I f p (chartFrameFib I centre p Gamma) := by
    simpa only [p, e, chartFrameFib] using hfirst
  have hGamma := congrArg
    (fun xi : TangentSpace I p →L[ℝ] ℝ ↦ xi (chartFrameFib I centre p Gamma))
    (InvariantWeakLimitCarrier.localCotangentField_of_frame_readings
      I b hpSource (fun q ↦ mvfderiv I f q))
  rw [WeakCotangentGluing.localCotangentField,
    WeakCotangentTransition.chartCovector_chartFrameFib I hpSource] at hGamma
  unfold InvariantWeakW22.rawSecondChartReading
    ConnectionCompatibleWeakW22.rawFromFields
  change hessianField I f p (chartFrameFib I centre p (b i))
      (chartFrameFib I centre p (b j)) +
    WeakCotangentTransition.basisCovector b
      (fun k ↦ mvfderiv I f p (chartFrameFib I centre p (b k))) Gamma = _
  rw [← hGamma, ← hfirst']
  change
    fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i)) z (b j) -
        fderiv ℝ (chartRep I (A.centres n) f) z Gamma =
      hessianField I f p (chartFrameFib I centre p (b i))
        (chartFrameFib I centre p (b j)) at hcomponent
  linarith

end SteklovLean.RiemannianChartHessian

section AxiomCheck

/-- info: 'SteklovLean.RiemannianChartHessian.coefficients_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartHessian.coefficients_symm

/-- info: 'SteklovLean.RiemannianChartHessian.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartHessian.component

/-- info: 'SteklovLean.RiemannianChartHessian.rawSecondChartReading_eq_classicalSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartHessian.rawSecondChartReading_eq_classicalSecond

end AxiomCheck
