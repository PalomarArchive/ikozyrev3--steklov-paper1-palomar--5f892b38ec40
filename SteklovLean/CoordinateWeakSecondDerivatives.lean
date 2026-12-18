module

public import SteklovLean.CoordinateWeakD2
public import SteklovLean.InducedLeviCoefficientBounds

@[expose] public section

/-!
# Actual weak second derivatives of ambient coordinates

The metric product rule identifies the covariant coordinate Hessian plus the
actual Levi correction with the ordinary second derivative in a chart. The
weak derivative identity is derived from the immersion, rather than supplied
as semantic coordinate data.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.CoordinateWeakSecondDerivatives

open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open ImmersionCoordinateGradient ImmersionCoordinateHessian ImmersionLeviCivita
open ImmersionPointwiseSecondFundamentalForm CoordinateWeakD1 CoordinateWeakD2
open ImmersionGaussFormula ImmersionExtrinsicConnection
open InducedLeviChristoffelTransition InducedLeviCoefficientBounds ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- The actual coordinate differential applied to a differentiable tangent
section is differentiable; no weak derivative witness is needed. -/
theorem coordinateDifferential_apply_mdifferentiableAt
    (i : Fin 3) (p : M) (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q ↦ coordinateDifferential F i q (Y q)) p := by
  have heq : (fun q ↦ coordinateDifferential F i q (Y q)) =
      (fun q ↦ ambientCoordinate i (ambientPushforward F Y q)) := by
    funext q
    rw [coordinateDifferential_eq]
    rfl
  rw [heq]
  exact (ambientCoordinate i).mdifferentiableAt.comp p
    (ambientPushforward_mdifferentiableAt F p Y hY)

/-- The metric product rule for the actual coordinate differential and the
actual induced Levi connection, at an arbitrary differentiable section germ. -/
theorem mvfderiv_coordinateDifferential_apply
    (i : Fin 3) (p : M) (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (X : TangentSpace I p) :
    mvfderiv I (fun q ↦ coordinateDifferential F i q (Y q)) p X =
      coordinateIntrinsicHessian F i p X (Y p) +
        coordinateDifferential F i p (inducedLeviConnection F Y p X) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hmetric := inducedLeviConnection_metric F
  unfold TangentContorsion.TangentMetricCompatible at hmetric
  rw [CovariantDerivative.isMetricCompatible_iff] at hmetric
  have hrule := hmetric (tangentExtension_mdifferentiableAt p X)
    (coordinateGradient_mdifferentiableAt F i p) hY
  have heq : (fun q ↦ inner ℝ (coordinateGradient F q i) (Y q)) =
      (fun q ↦ coordinateDifferential F i q (Y q)) := by
    funext q
    exact pullbackInner_coordinateGradient_eq_coordinateDifferential F q i (Y q)
  rw [heq, tangentExtension_apply_self] at hrule
  simp only [tangentExtension_apply_self] at hrule
  change mvfderiv I (fun q ↦ coordinateDifferential F i q (Y q)) p X =
    pullbackInner F p (inducedLeviConnection F (fun q ↦ coordinateGradient F q i) p X) (Y p) +
      pullbackInner F p (coordinateGradient F p i) (inducedLeviConnection F Y p X) at hrule
  calc
    mvfderiv I (fun q ↦ coordinateDifferential F i q (Y q)) p X =
        pullbackInner F p
          (inducedLeviConnection F (fun q ↦ coordinateGradient F q i) p X) (Y p) +
          pullbackInner F p (coordinateGradient F p i) (inducedLeviConnection F Y p X) := hrule
    _ = coordinateIntrinsicHessian F i p X (Y p) +
        coordinateDifferential F i p (inducedLeviConnection F Y p X) := by
      rw [coordinateGradient_eq_grad_fun F i,
        pullbackInner_coordinateGradient_eq_coordinateDifferential]
      rfl

omit [T2Space M] in
/-- The actual scalar chart representative is C² at every point of the
open chart test domain. The physical boundary is not used as a test domain. -/
theorem contDiffAt_coordinate_chartRep (i : Fin 3) (c : M) {y : E}
    (hy : y ∈ chartU I c) :
    ContDiffAt ℝ 2 (chartRep I c (F.immersionCoordinate i)) y := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hin : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I c).symm y :=
    (contMDiffWithinAt_extChartAt_symm_range c (chartU_subset_target I c hy)).contMDiffAt
      (range_mem_nhds_of_mem_chartU I hy)
  exact ((F.immersionCoordinate_contMDiff_two i _).comp y hin).contDiffAt.congr_of_eventuallyEq
    (chartRep_eventuallyEq I c (F.immersionCoordinate i) hy)

omit [T2Space M] in
/-- The canonical first coefficient pulls back to the actual first derivative. -/
theorem coordinateChartFirst_comp_symm (i : Fin 3) (c : M) {y : E}
    (hy : y ∈ chartU I c) :
    coordinateChartFirst F i c ((extChartAt I c).symm y) =
      fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  unfold coordinateChartFirst
  rw [(extChartAt I c).right_inv (chartU_subset_target I c hy)]

/-- The canonical raw coefficient really is the ordinary iterated chart
derivative. Metric compatibility and torsion-freeness supply its Levi correction. -/
theorem coordinateChartRawSecond_comp_symm_eq_fderiv
    (i : Fin 3) (c : M) {y : E} (hy : y ∈ chartU I c) (v w : E) :
    coordinateChartRawSecond F i c ((extChartAt I c).symm y) v w =
      fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) z v) y w := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let p := (extChartAt I c).symm y
  let Y := chartConstantField (I := I) c v
  let a : M → ℝ := fun q ↦ coordinateDifferential F i q (Y q)
  have hp : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target (chartU_subset_target I c hy)
  have hpy : extChartAt I c p = y := (extChartAt I c).right_inv (chartU_subset_target I c hy)
  have hY := chartConstantField_mdifferentiableAt (I := I) c p v hp
  have ha := coordinateDifferential_apply_mdifferentiableAt F i p Y hY
  have hc := ChartDerivComp.hasFDerivWithinAt_comp_chart I hp ha
  rw [hpy] at hc
  have hc' := hc.hasFDerivAt (range_mem_nhds_of_mem_chartU I hy)
  have heq : (fun z ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) z v) =ᶠ[𝓝 y]
      (a ∘ (extChartAt I c).symm) := by
    filter_upwards [(isOpen_chartU I c).mem_nhds hy] with z hz
    exact fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame I F i c hz v
  have hraw : fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) z v) y w =
      coordinateIntrinsicHessian F i p (chartFrameFib I c p w) (chartFrameFib I c p v) +
        coordinateDifferential F i p
          (inducedLeviConnection F Y p (chartFrameFib I c p w)) := by
    rw [heq.fderiv_eq, hc'.fderiv]
    exact mvfderiv_coordinateDifferential_apply F i p Y hY (chartFrameFib I c p w)
  have hcorr : inducedLeviConnection F Y p (chartFrameFib I c p w) =
      chartFrameFib I c p (inducedLeviChristoffel F c p v w) := by
    rw [← chartFrame_christoffel_eq_cov I (inducedLeviConnection F) c p w v hp]
    exact congrArg (chartFrameFib I c p)
      (InducedCorrectedHessianBundle.inducedLeviChristoffel_symm F c p hp w v)
  rw [hcorr, coordinateIntrinsicHessian_symm F i p] at hraw
  rw [hraw]
  change coordinateChartRawSecond F i c p v w = _
  simp only [coordinateChartRawSecond, coordinateChartTensor,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply]
  congr 1
  rw [coordinateChartFirst, hpy]
  exact fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame I F i c hy _

omit [T2Space M] in
/-- Both ordinary weak derivative identities and all three compact local L²
slots follow from C² regularity of the immersion on the full open chart domain. -/
theorem actualCoordinate_hasWeakSecondLineDerivAtOnLocallyL2
    (μ : Measure E) [μ.IsAddHaarMeasure] (i : Fin 3) (c : M) (v w : E) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (F.immersionCoordinate i))
      (fun y ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) z v) y w)
      v w (chartU I c) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let f := chartRep I c (F.immersionCoordinate i)
  have hf : ∀ y ∈ chartU I c, ContDiffAt ℝ 2 f y :=
    fun _ hy ↦ contDiffAt_coordinate_chartRep F i c hy
  have hf1 : ∀ y ∈ chartU I c,
      ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ f z v) y := by
    intro y hy
    exact ((hf y hy).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hc0 : ContinuousOn f (chartU I c) :=
    fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (fun y ↦ fderiv ℝ f y v) (chartU I c) :=
    fun y hy ↦ (hf1 y hy).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w) (chartU I c) := by
    intro y hy
    have h : ContDiffAt ℝ 0 (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t v) z w) y :=
      ((hf1 y hy).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact h.continuousAt.continuousWithinAt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact WeakDeriv.hasWeakLineDerivAtOn_of_differentiableOn (isOpen_chartU I c) v
      (fun y hy ↦ (hf y hy).differentiableAt (by norm_num)) hc0 hc1
  · exact WeakDeriv.hasWeakLineDerivAtOn_of_differentiableOn (isOpen_chartU I c) w
      (fun y hy ↦ (hf1 y hy).differentiableAt (by norm_num)) hc1 hc2
  · intro K hK hKU
    exact ⟨SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hc0.mono hKU),
      SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hc1.mono hKU),
      SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hc2.mono hKU)⟩

/-- The exact canonical D1/D2 coefficient contract required by the coordinate
carrier, now proved from F with no supplied weak-reading hypothesis. -/
theorem canonicalCoordinate_hasWeakSecondLineDerivAtOnLocallyL2
    (μ : Measure E) [μ.IsAddHaarMeasure] (i : Fin 3)
    (b : Module.Basis (Fin 2) ℝ E) (c : M) (a d : Fin 2) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (F.immersionCoordinate i))
      (fun y ↦ coordinateWeakFirstCoefficient F i b c a ((extChartAt I c).symm y))
      (fun y ↦ coordinateWeakSecondCoefficient F i b c a d ((extChartAt I c).symm y))
      (b a) (b d) (chartU I c) := by
  apply (actualCoordinate_hasWeakSecondLineDerivAtOnLocallyL2 F μ i c (b a) (b d)).congr_on
    (fun _ _ ↦ rfl)
  · intro y hy
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L (b a))
      (coordinateChartFirst_comp_symm F i c hy)).symm
  · intro y hy
    exact (coordinateChartRawSecond_comp_symm_eq_fderiv F i c hy (b a) (b d)).symm

omit [T2Space M] in
/-- The first differential coefficients vary continuously on the actual
interior chart patch. -/
theorem continuousOn_coordinateChartFirst (i : Fin 3) (c : M) :
    ContinuousOn (coordinateChartFirst F i c) (chartPatch I c (chartU I c)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hc : ContinuousOn (fderiv ℝ (chartRep I c (F.immersionCoordinate i))) (chartU I c) := by
    intro y hy
    have h : ContDiffAt ℝ 1 (fderiv ℝ (chartRep I c (F.immersionCoordinate i))) y :=
      (contDiffAt_coordinate_chartRep F i c hy).fderiv_right (by norm_num)
    exact h.continuousAt.continuousWithinAt
  exact hc.comp ((continuousOn_extChartAt c).mono inter_subset_left) (fun _ hp ↦ hp.2)

/-- Every canonical raw second coefficient is continuous on the actual
interior chart patch, because it is the genuine second derivative there. -/
theorem continuousOn_coordinateChartRawSecond_apply (i : Fin 3) (c : M) (v w : E) :
    ContinuousOn (fun p ↦ coordinateChartRawSecond F i c p v w)
      (chartPatch I c (chartU I c)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let f := chartRep I c (F.immersionCoordinate i)
  have hc : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w) (chartU I c) := by
    intro y hy
    have h1 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ f z v) y :=
      ((contDiffAt_coordinate_chartRep F i c hy).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ 0 (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t v) z w) y :=
      (h1.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact h2.continuousAt.continuousWithinAt
  apply (hc.comp ((continuousOn_extChartAt c).mono inter_subset_left)
    (fun _ hp ↦ hp.2)).congr
  intro p hp
  have h := coordinateChartRawSecond_comp_symm_eq_fderiv F i c hp.2 v w
  rw [(extChartAt I c).left_inv hp.1] at h
  exact h

/-- Corrected coordinate Hessian readings are continuous; their measurability
is derived from the actual derivatives and continuous Levi correction. -/
theorem continuousOn_coordinateChartTensor_apply (i : Fin 3)
    (b : Module.Basis (Fin 2) ℝ E) (c : M) (a d : Fin 2) :
    ContinuousOn (fun p ↦ coordinateChartTensor F i c p (b a) (b d))
      (chartPatch I c (chartU I c)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hsub : chartPatch I c (chartU I c) ⊆ (chartAt H c).source := by
    intro p hp
    simpa only [extChartAt_source] using hp.1
  have hΓ := (continuousOn_inducedLeviChristoffel_apply I F b c a d).mono hsub
  have hc := (continuousOn_coordinateChartRawSecond_apply F i c (b a) (b d)).sub
    ((continuousOn_coordinateChartFirst F i c).clm_apply hΓ)
  apply hc.congr
  intro p _
  simp only [coordinateChartRawSecond, Pi.sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.postcomp_apply]
  ring

/-- Measurability of all canonical first, raw second and corrected tensor
readings under any measure restricted to the honest interior chart patch. -/
theorem canonicalCoordinate_coefficients_aestronglyMeasurable
    (ν : Measure M) (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E) (c : M) :
    (∀ a, AEStronglyMeasurable (coordinateWeakFirstCoefficient F i b c a)
      (ν.restrict (chartPatch I c (chartU I c)))) ∧
    (∀ a d, AEStronglyMeasurable (coordinateWeakSecondCoefficient F i b c a d)
      (ν.restrict (chartPatch I c (chartU I c)))) ∧
    (∀ a d, AEStronglyMeasurable (fun p ↦ coordinateChartTensor F i c p (b a) (b d))
      (ν.restrict (chartPatch I c (chartU I c)))) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hU : MeasurableSet (chartPatch I c (chartU I c)) :=
    ((continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
      (isOpen_chartU I c)).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ((continuousOn_coordinateChartFirst F i c).clm_apply continuousOn_const).aestronglyMeasurable hU
  · intro a d
    exact (continuousOn_coordinateChartRawSecond_apply F i c (b a) (b d)).aestronglyMeasurable hU
  · intro a d
    exact (continuousOn_coordinateChartTensor_apply F i b c a d).aestronglyMeasurable hU

end SteklovLean.CoordinateWeakSecondDerivatives

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.coordinateDifferential_apply_mdifferentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.coordinateDifferential_apply_mdifferentiableAt

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.mvfderiv_coordinateDifferential_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.mvfderiv_coordinateDifferential_apply

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.contDiffAt_coordinate_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.contDiffAt_coordinate_chartRep

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.coordinateChartFirst_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.coordinateChartFirst_comp_symm

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.coordinateChartRawSecond_comp_symm_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.coordinateChartRawSecond_comp_symm_eq_fderiv

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.actualCoordinate_hasWeakSecondLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.actualCoordinate_hasWeakSecondLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.canonicalCoordinate_hasWeakSecondLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.canonicalCoordinate_hasWeakSecondLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartFirst

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartRawSecond_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartRawSecond_apply

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartTensor_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.continuousOn_coordinateChartTensor_apply

/-- info: 'SteklovLean.CoordinateWeakSecondDerivatives.canonicalCoordinate_coefficients_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakSecondDerivatives.canonicalCoordinate_coefficients_aestronglyMeasurable
