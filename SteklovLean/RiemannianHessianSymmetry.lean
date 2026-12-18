module

public import SteklovLean.RiemannianChartHessian
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-!
# Pointwise symmetry of the intrinsic scalar Hessian

For the intrinsic Levi--Civita connection, Clairaut symmetry in an interior
chart and torsion freedom give symmetry of the lowered scalar Hessian.  The
identity extends to the physical boundary by continuity and density of the
interior.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.RiemannianHessianSymmetry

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

/-- The lowered intrinsic Hessian is symmetric at an interior point. -/
theorem inner_hessian_symm_of_isInteriorPoint {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) (hpint : I.IsInteriorPoint p)
    (X Y : TangentSpace I p) :
    inner ℝ (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
        f p X) Y =
      inner ℝ (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
        f p Y) X := by
  let tau := trivializationAt E (TangentSpace I (M := M)) p
  let v : E := tau.continuousLinearMapAt ℝ p X
  let w : E := tau.continuousLinearMapAt ℝ p Y
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hy : extChartAt I p p ∈ chartU I p := by
    exact ⟨(extChartAt I p).map_source (by simpa only [extChartAt_source] using hp), hpint⟩
  have hX : chartConstantField (I := I) p v p = X := by
    change chartFrameFib I p p v = X
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    exact tau.symmL_continuousLinearMapAt hp X
  have hY : chartConstantField (I := I) p w p = Y := by
    change chartFrameFib I p p w = Y
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    exact tau.symmL_continuousLinearMapAt hp Y
  have hvw := RiemannianChartHessian.component I p isOpen_univ
    hf.contMDiffOn p hp (mem_univ p) hy v w
  have hwv := RiemannianChartHessian.component I p isOpen_univ
    hf.contMDiffOn p hp (mem_univ p) hy w v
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
  simp only [RiemannianChartHessian.hessianField_apply] at hvw hwv
  rw [← hwv, ← hvw, RiemannianChartHessian.coefficients_symm I p p hp w v,
    hclairaut]

set_option linter.style.haveILetI false in
/-- The lowered intrinsic Hessian is symmetric at every point, including the
physical boundary. -/
theorem inner_hessian_symm {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) (X Y : TangentSpace I p) :
    inner ℝ (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
        f p X) Y =
      inner ℝ (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
        f p Y) X := by
  let tau := trivializationAt E (TangentSpace I (M := M)) p
  let v : E := tau.continuousLinearMapAt ℝ p X
  let w : E := tau.continuousLinearMapAt ℝ p Y
  let S : Set M := (extChartAt I p).source
  let frame (a : E) (q : M) : TangentSpace I q := chartFrameFib I p q a
  let qxy : M → ℝ := fun q ↦ inner ℝ
    (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
      f q (frame v q)) (frame w q)
  let qyx : M → ℝ := fun q ↦ inner ℝ
    (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
      f q (frame w q)) (frame v q)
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
        (CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
          f q (frame a q))) S :=
    CovariantHessian.hessian_continuousOn_apply_of_continuous_section I
      (RiemannianLeviCivita.connection (M := M) I)
      (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I)
      (ContGrad.contMDiff_grad_of_contMDiff_two I hf) (hframe a)
  have hqxy : ContinuousOn qxy S :=
    ContinuousOn.inner_bundle (hhess v) (hframe w)
  have hqyx : ContinuousOn qyx S :=
    ContinuousOn.inner_bundle (hhess w) (hframe v)
  have heq : Set.EqOn qxy qyx (S ∩ I.interior M) := by
    intro q hq
    exact inner_hessian_symm_of_isInteriorPoint I hf q hq.2 (frame v q) (frame w q)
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
    obtain ⟨z, hzV, hzint⟩ := (mem_closure_iff_nhds.mp hepcl) V hV
    have hzimage : z ∈ e '' (U ∩ S) := hVsub ⟨hzV, interior_subset hzint⟩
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
  have hcentre : qxy p = qyx p := tendsto_nhds_unique (hlimxy.congr' hevent) hlimyx
  have hframeX : frame v p = X := by
    change chartFrameFib I p p v = X
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I (mem_chart_source H p)]
    exact tau.symmL_continuousLinearMapAt (mem_chart_source H p) X
  have hframeY : frame w p = Y := by
    change chartFrameFib I p p w = Y
    unfold chartFrameFib
    rw [chartFrame_eq_symmL I (mem_chart_source H p)]
    exact tau.symmL_continuousLinearMapAt (mem_chart_source H p) Y
  simpa only [qxy, qyx, hframeX, hframeY] using hcentre

end SteklovLean.RiemannianHessianSymmetry

section AxiomCheck

/-- info: 'SteklovLean.RiemannianHessianSymmetry.inner_hessian_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHessianSymmetry.inner_hessian_symm

end AxiomCheck
