module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-! # Transport of a smooth atlas along a homeomorphism of existing spaces

The target retains its given topology. The explicit transported charts retain
the source chart coordinates, including half-space boundary coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace SteklovLean.SmoothHomeomorphTransport
variable {𝕜 E H M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M]
  (h : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H)

@[instance_reducible]
def chartedSpace : ChartedSpace H N where
  atlas := (fun e : OpenPartialHomeomorph M H => h.symm.transOpenPartialHomeomorph e) '' atlas H M
  chartAt x := h.symm.transOpenPartialHomeomorph (chartAt H (h.symm x))
  mem_chart_source x := mem_chart_source H (h.symm x)
  chart_mem_atlas x := ⟨chartAt H (h.symm x),chart_mem_atlas H (h.symm x),rfl⟩

theorem chartAt_eq (x : N) :
    letI : ChartedSpace H N := chartedSpace h
    chartAt H x = h.symm.transOpenPartialHomeomorph (chartAt H (h.symm x)) := rfl

/-- Every change of transported coordinates is exactly the old change. -/
theorem transition_eq (e e' : OpenPartialHomeomorph M H) :
    (h.symm.transOpenPartialHomeomorph e).symm.trans
      (h.symm.transOpenPartialHomeomorph e') = e.symm.trans e' := by
  apply OpenPartialHomeomorph.ext
  · intro z
    simp [Homeomorph.transOpenPartialHomeomorph]
  · intro z
    simp [Homeomorph.transOpenPartialHomeomorph]
  · ext z
    simp [Homeomorph.transOpenPartialHomeomorph]

/-- Smoothness of the new manifold follows from its actual atlas transitions. -/
theorem isManifold (n : WithTop ℕ∞) [IsManifold I n M] :
    letI : ChartedSpace H N := chartedSpace h
    IsManifold I n N := by
  letI : ChartedSpace H N := chartedSpace h
  change IsManifold I n N
  refine { compatible := ?_ }
  intro e e' he he'
  obtain ⟨a,ha,rfl⟩ := he
  obtain ⟨b,hb,rfl⟩ := he'
  rw [transition_eq]
  exact (contDiffGroupoid n I).compatible ha hb

/-- Forward coordinate readings agree with the source chart readings. -/
theorem extChartAt_apply (x : M) (y : N) :
    letI : ChartedSpace H N := chartedSpace h
    extChartAt I (h x) y = extChartAt I x (h.symm y) := by
  letI : ChartedSpace H N := chartedSpace h
  simp [extChartAt,chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph]

/-- The true inverse extended charts also transport globally as functions. -/
theorem extChartAt_symm_apply (x : M) (z : E) :
    letI : ChartedSpace H N := chartedSpace h
    (extChartAt I (h x)).symm z = h ((extChartAt I x).symm z) := by
  letI : ChartedSpace H N := chartedSpace h
  simp [extChartAt,chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph]

/-- The given homeomorphism is smooth for the proved transported structure. -/
theorem contMDiff (n : WithTop ℕ∞) :
    letI : ChartedSpace H N := chartedSpace h
    ContMDiff I I n h := by
  letI : ChartedSpace H N := chartedSpace h
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨h.continuous.continuousAt, ?_⟩
  have hid := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := n) (x := x))).2
  simpa only [Function.comp_def,extChartAt_apply,h.symm_apply_apply,id_eq] using hid

/-- Smoothness of the global inverse is derived from the same chart identities. -/
theorem contMDiff_symm (n : WithTop ℕ∞) :
    letI : ChartedSpace H N := chartedSpace h
    ContMDiff I I n h.symm := by
  letI : ChartedSpace H N := chartedSpace h
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨h.symm.continuous.continuousAt, ?_⟩
  have hid := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := n) (x := h.symm y))).2
  have he : (extChartAt I y).symm = h ∘ (extChartAt I (h.symm y)).symm := by
    funext z
    simpa only [h.apply_symm_apply,Function.comp_apply] using extChartAt_symm_apply h I (h.symm y) z
  have hp := extChartAt_apply h I (h.symm y) y
  rw [h.apply_symm_apply] at hp
  rw [he,hp]
  simpa only [Function.comp_def,h.symm_apply_apply,extChartAt_apply,h.apply_symm_apply,id_eq] using hid

/-- A manifold boundary point corresponds to a boundary point of the original source. -/
theorem isInteriorPoint_iff (x : M) :
    letI : ChartedSpace H N := chartedSpace h
    I.IsInteriorPoint (h x) ↔ I.IsInteriorPoint x := by
  letI : ChartedSpace H N := chartedSpace h
  simp only [ModelWithCorners.IsInteriorPoint,extChartAt_apply,h.symm_apply_apply]

theorem isBoundaryPoint_iff (x : M) :
    letI : ChartedSpace H N := chartedSpace h
    I.IsBoundaryPoint (h x) ↔ I.IsBoundaryPoint x := by
  letI : ChartedSpace H N := chartedSpace h
  rw [I.isBoundaryPoint_iff,I.isBoundaryPoint_iff]
  simp only [extChartAt_apply,h.symm_apply_apply]

/-- A bundled diffeomorphism, with the original map and original inverse. -/
def diffeomorph (n : WithTop ℕ∞) :
    letI : ChartedSpace H N := chartedSpace h
    Diffeomorph I I M N n :=
  letI : ChartedSpace H N := chartedSpace h
  { toEquiv := h.toEquiv
    contMDiff_toFun := contMDiff h I n
    contMDiff_invFun := contMDiff_symm h I n }

/-- The tangent map is the identity in the retained preferred coordinates. -/
theorem mfderiv_eq_id (x : M) :
    letI : ChartedSpace H N := chartedSpace h
    mfderiv I I h x = (ContinuousLinearMap.id 𝕜 E) := by
  letI : ChartedSpace H N := chartedSpace h
  change (mfderiv I I h x : E →L[𝕜] E) = _
  rw [mfderiv,ite_eq_left ((contMDiff h I 1).mdifferentiable (by norm_num) x)]
  have hid := mfderiv_id (I := I) (x := x)
  rw [mfderiv,ite_eq_left mdifferentiableAt_id] at hid
  change (fderivWithin 𝕜 (writtenInExtChartAt I I x id) (range I)
    (extChartAt I x x) : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E at hid
  have he : writtenInExtChartAt I I x h = writtenInExtChartAt I I x id := by
    funext z
    simp only [writtenInExtChartAt,Function.comp_def,extChartAt_apply,h.symm_apply_apply,id_eq]
  rw [he]
  exact hid

/-- The inverse tangent map also uses the same actual preferred coordinates. -/
theorem mfderiv_symm_eq_id (y : N) :
    letI : ChartedSpace H N := chartedSpace h
    mfderiv I I h.symm y = (ContinuousLinearMap.id 𝕜 E) := by
  letI : ChartedSpace H N := chartedSpace h
  change (mfderiv I I h.symm y : E →L[𝕜] E) = _
  rw [mfderiv,ite_eq_left ((contMDiff_symm h I 1).mdifferentiable (by norm_num) y)]
  change (fderivWithin 𝕜 (writtenInExtChartAt I I y h.symm) (range I)
    (extChartAt I y y) : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E
  have hid := mfderiv_id (I := I) (x := h.symm y)
  rw [mfderiv,ite_eq_left mdifferentiableAt_id] at hid
  change (fderivWithin 𝕜 (writtenInExtChartAt I I (h.symm y) id) (range I)
    (extChartAt I (h.symm y) (h.symm y)) : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E at hid
  have hp := extChartAt_apply h I (h.symm y) y
  rw [h.apply_symm_apply] at hp
  have he : (extChartAt I y).symm = h ∘ (extChartAt I (h.symm y)).symm := by
    funext z
    simpa only [h.apply_symm_apply,Function.comp_apply] using extChartAt_symm_apply h I (h.symm y) z
  simp only [writtenInExtChartAt,Function.comp_def,id_eq] at hid ⊢
  rw [he,hp]
  simpa only [Function.comp_def,h.symm_apply_apply] using hid

/-- Every smooth source chart, including a derived normal-form chart, is
smooth in both directions after transport to the target. -/
theorem transported_mem_maximalAtlas (n : WithTop ℕ∞) [IsManifold I n M]
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M) :
    letI : ChartedSpace H N := chartedSpace h
    h.symm.transOpenPartialHomeomorph e ∈ IsManifold.maximalAtlas I n N := by
  letI : ChartedSpace H N := chartedSpace h
  letI : IsManifold I n N := isManifold h I n
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · simpa [Homeomorph.transOpenPartialHomeomorph] using
      (contMDiffOn_of_mem_maximalAtlas he).comp (contMDiff_symm h I n).contMDiffOn
        (fun _ hx => hx)
  · simpa [Homeomorph.transOpenPartialHomeomorph] using
      (contMDiff h I n).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)

variable {E' H' W : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] [TopologicalSpace W] [ChartedSpace H' W]
  (J : ModelWithCorners 𝕜 E' H')

/-- Transport a genuine immersion by transporting its proved local normal
forms, with the same global complement. No immersion conclusion is assumed. -/
theorem isImmersion_comp_symm (n : WithTop ℕ∞) [IsManifold I n M]
    (f : M → W) (hf : IsImmersion I J n f) :
    letI : ChartedSpace H N := chartedSpace h
    IsImmersion I J n (f ∘ h.symm) := by
  letI : ChartedSpace H N := chartedSpace h
  rcases hf with ⟨F,instF,instSpace,hf⟩
  letI := instF
  letI := instSpace
  refine ⟨F,instF,instSpace,?_⟩
  intro y
  have hx := hf (h.symm y)
  apply IsImmersionAtOfComplement.mk_of_charts hx.equiv
    (h.symm.transOpenPartialHomeomorph hx.domChart) hx.codChart
    hx.mem_domChart_source hx.mem_codChart_source
    (transported_mem_maximalAtlas h I n hx.domChart hx.domChart_mem_maximalAtlas)
    hx.codChart_mem_maximalAtlas
  · intro z hz
    exact hx.source_subset_preimage_source hz
  · intro z hz
    simpa [Function.comp_def,Homeomorph.transOpenPartialHomeomorph,
      OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm] using
      hx.writtenInCharts hz

end SteklovLean.SmoothHomeomorphTransport

/-- info: 'SteklovLean.SmoothHomeomorphTransport.transition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.transition_eq

/-- info: 'SteklovLean.SmoothHomeomorphTransport.isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.isManifold

/-- info: 'SteklovLean.SmoothHomeomorphTransport.extChartAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.extChartAt_apply

/-- info: 'SteklovLean.SmoothHomeomorphTransport.extChartAt_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.extChartAt_symm_apply

/-- info: 'SteklovLean.SmoothHomeomorphTransport.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.contMDiff

/-- info: 'SteklovLean.SmoothHomeomorphTransport.contMDiff_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.contMDiff_symm

/-- info: 'SteklovLean.SmoothHomeomorphTransport.isInteriorPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.isInteriorPoint_iff

/-- info: 'SteklovLean.SmoothHomeomorphTransport.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.isBoundaryPoint_iff

/-- info: 'SteklovLean.SmoothHomeomorphTransport.diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.diffeomorph

/-- info: 'SteklovLean.SmoothHomeomorphTransport.mfderiv_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.mfderiv_eq_id

/-- info: 'SteklovLean.SmoothHomeomorphTransport.mfderiv_symm_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.mfderiv_symm_eq_id

/-- info: 'SteklovLean.SmoothHomeomorphTransport.transported_mem_maximalAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.transported_mem_maximalAtlas

/-- info: 'SteklovLean.SmoothHomeomorphTransport.isImmersion_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHomeomorphTransport.isImmersion_comp_symm
