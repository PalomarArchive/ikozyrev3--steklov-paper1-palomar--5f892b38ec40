module

public import SteklovLean.ClassicalChartMetricHessian
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-!
# Pointwise symmetry of the scalar induced Hessian

The chart formula for the metric Hessian, Clairaut symmetry of the ordinary
second derivative, and torsion freeness of the induced Levi connection imply
symmetry first at interior points.  The final theorem below also covers points
on the manifold boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.ScalarInducedHessianSymmetry

open ClosableManifold ClassicalWeakChartDerivative
open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- At an interior point, the two scalar readings of the induced metric Hessian
agree.  This is the direct chart computation: the ordinary second derivative
commutes by Clairaut and the two Christoffel inputs commute by torsion freeness. -/
theorem inner_hessian_symm_of_isInteriorPoint
    (F : C2Immersion (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) (hpint : I.IsInteriorPoint p)
    (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p X) Y =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p Y) X := by
  intro g instMetric
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let τ := trivializationAt E (TangentSpace I (M := M)) p
  let v : E := τ.continuousLinearMapAt ℝ p X
  let w : E := τ.continuousLinearMapAt ℝ p Y
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hy : extChartAt I p p ∈ chartU I p := by
    exact ⟨(extChartAt I p).map_source (by simpa only [extChartAt_source] using hp), hpint⟩
  have hX : chartConstantField (I := I) p v p = X := by
    change chartFrameFib I p p v = X
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    exact τ.symmL_continuousLinearMapAt hp X
  have hY : chartConstantField (I := I) p w p = Y := by
    change chartFrameFib I p p w = Y
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    exact τ.symmL_continuousLinearMapAt hp Y
  have hvw := ClassicalChartMetricHessian.component F p isOpen_univ
    hf.contMDiffOn p hp (mem_univ p) hy v w
  have hwv := ClassicalChartMetricHessian.component F p isOpen_univ
    hf.contMDiffOn p hp (mem_univ p) hy w v
  dsimp only at hvw hwv
  have hchart : ContDiffAt ℝ 2 (chartRep I p f) (extChartAt I p p) :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I p isOpen_univ
      hf.contMDiffOn ⟨hy, mem_univ p⟩
  have hfirst : ContDiffAt ℝ 1 (fderiv ℝ (chartRep I p f)) (extChartAt I p p) :=
    hchart.fderiv_right (by norm_num)
  have hslicevw :
      fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I p f) y v) (extChartAt I p p) w =
        fderiv ℝ (fderiv ℝ (chartRep I p f)) (extChartAt I p p) w v := by
    rw [fderiv_clm_apply]
    · simp
    · exact hfirst.differentiableAt (by norm_num)
    · exact differentiableAt_const (c := v)
  have hslicewv :
      fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I p f) y w) (extChartAt I p p) v =
        fderiv ℝ (fderiv ℝ (chartRep I p f)) (extChartAt I p p) v w := by
    rw [fderiv_clm_apply]
    · simp
    · exact hfirst.differentiableAt (by norm_num)
    · exact differentiableAt_const (c := w)
  have hclairaut :
      fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I p f) y v) (extChartAt I p p) w =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I p f) y w) (extChartAt I p p) v := by
    rw [hslicevw, hslicewv]
    exact hchart.isSymmSndFDerivAt (by norm_num) w v
  rw [hX, hY] at hvw hwv
  rw [← hvw, ← hwv,
    InducedCorrectedHessianBundle.inducedLeviChristoffel_symm F p p hp v w,
    hclairaut]

set_option linter.style.haveILetI false in
/-- The bilinear form obtained by lowering the output index of the genuine
induced covariant Hessian is symmetric at every manifold point.  In particular,
the statement includes physical boundary points: symmetry on the dense
interior extends to the chart centre by continuity of the Hessian section and
of the chart frame. -/
theorem inner_hessian_symm
    (F : C2Immersion (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M)
    (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p X) Y =
      inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p Y) X := by
  intro g instMetric
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let τ := trivializationAt E (TangentSpace I (M := M)) p
  let v : E := τ.continuousLinearMapAt ℝ p X
  let w : E := τ.continuousLinearMapAt ℝ p Y
  let S : Set M := (extChartAt I p).source
  let frame (a : E) (q : M) : TangentSpace I q := chartFrameFib I p q a
  let qxy : M → ℝ := fun q ↦ inner ℝ
    (CovariantHessian.hessian I (inducedLeviConnection F) f q (frame v q)) (frame w q)
  let qyx : M → ℝ := fun q ↦ inner ℝ
    (CovariantHessian.hessian I (inducedLeviConnection F) f q (frame w q)) (frame v q)
  have hS : IsOpen S := by
    simpa only [S, extChartAt_source] using (chartAt H p).open_source
  have hpS : p ∈ S := by
    simpa only [S, extChartAt_source] using (mem_chart_source H p)
  have hframe (a : E) : ContinuousOn
      (fun q : M ↦ TotalSpace.mk' E q (frame a q)) S := by
    have hbase := SteklovLean.continuousOn_mk_chartFrame I p a
    let e := extChartAt I p
    have hcomp := hbase.comp (continuousOn_extChartAt p) e.mapsTo
    refine hcomp.congr ?_
    intro q hq
    simp only [Function.comp_apply, frame]
    rw [e.left_inv hq]
  have hhess (a : E) : ContinuousOn
      (fun q : M ↦ TotalSpace.mk' E q
        (CovariantHessian.hessian I (inducedLeviConnection F) f q (frame a q))) S :=
    CovariantHessian.hessian_continuousOn_apply_of_continuous_section I
      (inducedLeviConnection F) (inducedLeviConnection_contMDiff_zero F)
      (ContGrad.contMDiff_grad_of_contMDiff_two I hf) (hframe a)
  have hqxy : ContinuousOn qxy S := by
    exact ContinuousOn.inner_bundle (hhess v) (hframe w)
  have hqyx : ContinuousOn qyx S := by
    exact ContinuousOn.inner_bundle (hhess w) (hframe v)
  have heq : Set.EqOn qxy qyx (S ∩ I.interior M) := by
    intro q hq
    exact inner_hessian_symm_of_isInteriorPoint F hf q hq.2 (frame v q) (frame w q)
  have hpcl : p ∈ closure (S ∩ I.interior M) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    let e := extChartAt I p
    have himage : e '' (U ∩ S) ∈ 𝓝[range I] e p := by
      rw [← map_extChartAt_nhds (I := I) p, Filter.mem_map]
      exact Filter.mem_of_superset (inter_mem hU (hS.mem_nhds hpS))
        (subset_preimage_image e (U ∩ S))
    have himageTarget : e '' (U ∩ S) ∈ 𝓝[e.target] e p := by
      rwa [nhdsWithin_extChartAt_target_eq (I := I) p]
    obtain ⟨V, hV, hVsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp himageTarget
    have hepcl : e p ∈ closure (interior e.target) :=
      extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) p)
    obtain ⟨z, hzV, hzint⟩ :=
      (mem_closure_iff_nhds.mp hepcl) V hV
    have hzimage : z ∈ e '' (U ∩ S) :=
      hVsub ⟨hzV, interior_subset hzint⟩
    obtain ⟨q, ⟨hqU, hqS⟩, hqz⟩ := hzimage
    refine ⟨q, hqU, hqS, ?_⟩
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H p) (by simpa only [S, extChartAt_source] using hqS)).mpr
    change e q ∈ interior e.target
    rw [hqz]
    exact hzint
  let L := 𝓝[S ∩ I.interior M] p
  letI : NeBot L := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hlimxy : Tendsto qxy L (𝓝 (qxy p)) :=
    (hqxy p hpS).continuousAt (hS.mem_nhds hpS) |>.mono_left inf_le_left
  have hlimyx : Tendsto qyx L (𝓝 (qyx p)) :=
    (hqyx p hpS).continuousAt (hS.mem_nhds hpS) |>.mono_left inf_le_left
  have hevent : qxy =ᶠ[L] qyx := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact heq hq
  have hcentre : qxy p = qyx p :=
    tendsto_nhds_unique (hlimxy.congr' hevent) hlimyx
  have hframeX : frame v p = X := by
    change chartFrameFib I p p v = X
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I (mem_chart_source H p)]
    exact τ.symmL_continuousLinearMapAt (mem_chart_source H p) X
  have hframeY : frame w p = Y := by
    change chartFrameFib I p p w = Y
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I (mem_chart_source H p)]
    exact τ.symmL_continuousLinearMapAt (mem_chart_source H p) Y
  simpa only [qxy, qyx, hframeX, hframeY] using hcentre

end SteklovLean.ScalarInducedHessianSymmetry

/-- info: 'SteklovLean.ScalarInducedHessianSymmetry.inner_hessian_symm_of_isInteriorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScalarInducedHessianSymmetry.inner_hessian_symm_of_isInteriorPoint

/-- info: 'SteklovLean.ScalarInducedHessianSymmetry.inner_hessian_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ScalarInducedHessianSymmetry.inner_hessian_symm
