module

public import SteklovLean.SmoothMapPullbackMetric
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

/-!
# Smooth pullback of a variable Riemannian metric

This file separates the analytic smoothness statement from nondegeneracy: a
`C^(m+1)` map pulls a `C^n` metric tensor back to a `C^m` bilinear-form
section.  Injectivity of the differential can then be used independently to
obtain a Riemannian metric.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Function Manifold Set
open scoped Bundle ContDiff Manifold

namespace SteklovLean.SmoothRiemannianMetricPullback

open ImmersionPullbackMetric

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
  [IsManifold I' 1 N]

/-- Pull back a varying metric tensor using the manifold derivative. -/
def metricPullbackInner {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  let T := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
    ℝ x hx
  let L : E →L[ℝ] E' := inTangentCoordinates I I' id f
    (fun y ↦ mfderiv I I' f y) x x
  let A : E' →L[ℝ] E' →L[ℝ] ℝ :=
    ContinuousLinearMap.inCoordinates E' (TangentSpace I')
      (E' →L[ℝ] ℝ) (fun z : N ↦ TangentSpace I' z →L[ℝ] ℝ)
      (f x) (f x) (f x) (f x) (g.inner (f x))
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp A L L
  let innerArrow : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    T.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  exact (T.arrowCongr innerArrow).symm B

@[simp]
theorem metricPullbackInner_apply {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x : M) (v w : TangentSpace I x) :
    metricPullbackInner g f x v w =
      g.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  simp [metricPullbackInner, inTangentCoordinates]
  rw [inCoordinates_apply_eq₂
    (FiberBundle.mem_baseSet_trivializationAt' (f x))
    (FiberBundle.mem_baseSet_trivializationAt' (f x)) (Set.mem_univ _)]
  rw [ContinuousLinearMap.inCoordinates_eq
    (FiberBundle.mem_baseSet_trivializationAt' x)
    (FiberBundle.mem_baseSet_trivializationAt' (f x))]
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hfx' : f x ∈
      (trivializationAt E' (TangentSpace I') (f x)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hsource (h : x ∈
      (trivializationAt E (TangentSpace I) x).baseSet)
      (z : TangentSpace I x) :
      (trivializationAt E (TangentSpace I) x ⟨x, z⟩).2 =
        ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
          ℝ x h) z := by
    exact congrFun
      ((trivializationAt E (TangentSpace I)
        x).continuousLinearEquivAt_apply ℝ x h).symm z
  have htarget (h : f x ∈
      (trivializationAt E' (TangentSpace I') (f x)).baseSet)
      (z : E') :
      (trivializationAt E' (TangentSpace I') (f x)).symm (f x) z =
        ((trivializationAt E' (TangentSpace I')
          (f x)).continuousLinearEquivAt ℝ (f x) h).symm z := by
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
    exact (Trivialization.symmL_apply _ h z).symm
  simp only [ContinuousLinearMap.comp_apply,
    Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  rw [hsource hx' v, hsource hx' w, htarget hfx', htarget hfx']
  have eS_proof (h : x ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
      (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x h =
        (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hx' := by
    rfl
  have eT_proof (h : f x ∈
      (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
      (trivializationAt E' (TangentSpace I')
          (f x)).continuousLinearEquivAt ℝ (f x) h =
        (trivializationAt E' (TangentSpace I')
          (f x)).continuousLinearEquivAt ℝ (f x) hfx' := by
    rfl
  simp_rw [eS_proof, eT_proof]
  let eS := (trivializationAt E (TangentSpace I)
    x).continuousLinearEquivAt ℝ x hx'
  let eT := (trivializationAt E' (TangentSpace I')
    (f x)).continuousLinearEquivAt ℝ (f x) hfx'
  change g.inner (f x)
      (eT.symm (eT (mfderiv I I' f x (eS.symm (eS v)))))
      (eT.symm (eT (mfderiv I I' f x (eS.symm (eS w))))) = _
  rw [eS.symm_apply_apply, eS.symm_apply_apply,
    eT.symm_apply_apply, eT.symm_apply_apply]

theorem metricPullbackInner_symm {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x : M) (v w : TangentSpace I x) :
    metricPullbackInner g f x v w = metricPullbackInner g f x w v := by
  rw [metricPullbackInner_apply, metricPullbackInner_apply]
  exact g.symm (f x) _ _

theorem metricPullbackInner_pos {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x : M)
    (hinj : Function.Injective (mfderiv I I' f x))
    (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < metricPullbackInner g f x v v := by
  rw [metricPullbackInner_apply]
  apply g.pos
  simpa using hinj.ne hv

/-- The differential of `f` in tangent coordinates fixed at `x₀` and
`f x₀`. -/
def metricDifferentialInCoordinates (f : M → N) (x₀ x : M) : E →L[ℝ] E' :=
  inTangentCoordinates I I' id f (fun y ↦ mfderiv I I' f y) x₀ x

/-- The target metric in the tangent trivialization based at `y₀`. -/
def metricInCoordinates {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (y₀ y : N) : E' →L[ℝ] E' →L[ℝ] ℝ :=
  (trivializationAt (E' →L[ℝ] E' →L[ℝ] ℝ)
    (fun z : N ↦ TangentSpace I' z →L[ℝ]
      TangentSpace I' z →L[ℝ] ℝ) y₀ ⟨y, g.inner y⟩).2

/-- The pullback tensor in tangent coordinates fixed at `x₀`. -/
def metricPullbackInnerInCoordinates {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x₀ x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  let L := metricDifferentialInCoordinates (I := I) (I' := I') f x₀ x
  (ContinuousLinearMap.precomp ℝ L).comp
    ((metricInCoordinates g (f x₀) (f x)).comp L)

theorem metricPullbackInner_trivializationAt {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) (x₀ x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hfx : f x ∈ (trivializationAt E' (TangentSpace I') (f x₀)).baseSet) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ]
        TangentSpace I z →L[ℝ] ℝ) x₀
      ⟨x, metricPullbackInner g f x⟩).2 =
        metricPullbackInnerInCoordinates (I := I) (I' := I') g f x₀ x := by
  ext v w
  rw [hom_trivializationAt_apply]
  change
    (ContinuousLinearMap.inCoordinates E (TangentSpace I)
      (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ)
      x₀ x x₀ x (metricPullbackInner g f x)) v w = _
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)]
  rw [metricPullbackInner_apply]
  simp only [metricPullbackInnerInCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    metricDifferentialInCoordinates, metricInCoordinates,
    inTangentCoordinates, id_eq]
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hfx hfx (Set.mem_univ _)]
  rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
  have hsource (h : x ∈
      (trivializationAt E (TangentSpace I) x₀).baseSet) (z : E) :
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt
        ℝ x h).symm z =
          (trivializationAt E (TangentSpace I) x₀).symm x z := by
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
    exact Trivialization.symmL_apply _ h z
  have htarget (h : f x ∈
      (trivializationAt E' (TangentSpace I') (f x₀)).baseSet)
      (z : E') :
      (trivializationAt E' (TangentSpace I') (f x₀)).symm (f x) z =
        ((trivializationAt E' (TangentSpace I')
          (f x₀)).continuousLinearEquivAt ℝ (f x) h).symm z := by
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
    exact (Trivialization.symmL_apply _ h z).symm
  simp only [ContinuousLinearMap.comp_apply,
    Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  symm
  rw [htarget hfx, htarget hfx]
  let eS := (trivializationAt E (TangentSpace I)
    x₀).continuousLinearEquivAt ℝ x hx
  let eT := (trivializationAt E' (TangentSpace I')
    (f x₀)).continuousLinearEquivAt ℝ (f x) hfx
  change g.inner (f x)
      (eT.symm (eT (mfderiv I I' f x (eS.symm v))))
      (eT.symm (eT (mfderiv I I' f x (eS.symm w)))) = _
  rw [eT.symm_apply_apply, eT.symm_apply_apply]
  rw [hsource hx v, hsource hx w]

/-- A `C^(m+1)` map pulls a `C^n` Riemannian metric back to a `C^m`
bilinear-form section on an open set. -/
theorem contMDiffOn_metricPullbackInner
    {m n : WithTop ℕ∞}
    (g : ContMDiffRiemannianMetric I' n E'
      (fun y : N ↦ TangentSpace I' y))
    (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I I' n f U) (hmn : m + 1 ≤ n) :
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ
      (E →L[ℝ] E →L[ℝ] ℝ))) m
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (metricPullbackInner (I := I) (I' := I') g f x)) U := by
  intro x₀ hx₀
  have hfAt : ContMDiffAt I I' n f x₀ :=
    (hf x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  have hD : ContMDiffAt I (modelWithCornersSelf ℝ (E →L[ℝ] E')) m
      (metricDifferentialInCoordinates (I := I) (I' := I') f x₀) x₀ :=
    hfAt.mfderiv_const hmn
  have hA_target : ContMDiffAt I' (modelWithCornersSelf ℝ
      (E' →L[ℝ] E' →L[ℝ] ℝ)) n
      (metricInCoordinates g (f x₀)) (f x₀) := by
    unfold metricInCoordinates
    rw [← Bundle.contMDiffAt_section]
    exact g.contMDiff.contMDiffAt
  have hA : ContMDiffAt I (modelWithCornersSelf ℝ
      (E' →L[ℝ] E' →L[ℝ] ℝ)) m
      (fun x ↦ metricInCoordinates g (f x₀) (f x)) x₀ :=
    by
      have hmn' : m ≤ n := le_self_add.trans hmn
      change ContMDiffAt I (modelWithCornersSelf ℝ
        (E' →L[ℝ] E' →L[ℝ] ℝ)) m
          (metricInCoordinates g (f x₀) ∘ f) x₀
      exact (hA_target.of_le hmn').comp x₀ (hfAt.of_le hmn')
  have hFirst : ContMDiffAt I (modelWithCornersSelf ℝ
      (E →L[ℝ] E' →L[ℝ] ℝ)) m
      (fun x ↦ (metricInCoordinates g (f x₀) (f x)).comp
        (metricDifferentialInCoordinates (I := I) (I' := I') f x₀ x)) x₀ :=
    hA.clm_comp hD
  have hPre : ContMDiffAt I (modelWithCornersSelf ℝ
      ((E' →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ)) m
      (fun x ↦ ContinuousLinearMap.precomp ℝ
        (metricDifferentialInCoordinates (I := I) (I' := I') f x₀ x)) x₀ :=
    hD.clm_precomp (F₃ := ℝ)
  have hmetric : ContMDiffAt I (modelWithCornersSelf ℝ
      (E →L[ℝ] E →L[ℝ] ℝ)) m
      (metricPullbackInnerInCoordinates (I := I) (I' := I') g f x₀) x₀ := by
    unfold metricPullbackInnerInCoordinates
    exact hPre.clm_comp hFirst
  apply hmetric.congr_of_eventuallyEq
  have hbase := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hfbase := hfAt.continuousAt.preimage_mem_nhds
    ((trivializationAt E' (TangentSpace I') (f x₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (f x₀)))
  filter_upwards [hbase, hfbase] with x hx hfx
  exact metricPullbackInner_trivializationAt g f x₀ x hx hfx

end SteklovLean.SmoothRiemannianMetricPullback

section AxiomCheck

open SteklovLean.SmoothRiemannianMetricPullback

/-- info: 'SteklovLean.SmoothRiemannianMetricPullback.contMDiffOn_metricPullbackInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_metricPullbackInner

/-- info: 'SteklovLean.SmoothRiemannianMetricPullback.metricPullbackInner_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metricPullbackInner_symm

/-- info: 'SteklovLean.SmoothRiemannianMetricPullback.metricPullbackInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metricPullbackInner_pos

end AxiomCheck
