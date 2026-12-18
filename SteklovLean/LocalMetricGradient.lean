module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.ContGrad

@[expose] public section

/-! # Local C¹ regularity of the metric gradient of a C² scalar function

Only regularity on the given open set is required. The total extension outside that set is
irrelevant, as needed for functions on an actual end chart.
-/

noncomputable section
open Bundle Set Module Filter
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace

namespace SteklovLean.LocalMetricGradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

theorem directional_contMDiffAt {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) {p : M} (hp : p ∈ U)
    (X : ∀ q : M, TangentSpace I q)
    (hX : ContMDiffAt I I.tangent 1 (T% X) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ mvfderiv I f q (X q)) p := by
  have htm := hf.contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hU.uniqueMDiffOn
  have hcomp := (htm (⟨p, X p⟩ : TangentBundle I M) hp).comp p
    hX.contMDiffWithinAt (fun q hq ↦ hq)
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 1)
  have h := (hsnd.contMDiffAt.comp_contMDiffWithinAt p hcomp).contMDiffAt (hU.mem_nhds hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hp] with q hq
  change mvfderiv I f q (X q) = mfderivWithin I 𝓘(ℝ, ℝ) f U q (X q)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hq)]
  rfl

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

open ContGrad

/-- Local C² scalar regularity and the actual C¹ metric imply C¹ regularity of its actual
metric gradient. No global extension regularity or supplied gradient witness is required. -/
theorem grad_contMDiffAt {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) {x : M} (hxU : x ∈ U) :
    ContMDiffAt I I.tangent 1 (T% (ContGrad.grad I f)) x := by
  haveI : IsManifold I (1 + 1) M := by
    norm_num
    exact inferInstance
  let τ := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let eb := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set c : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y i ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 c x := by
    rw [contMDiffAt_pi_space]
    intro i
    exact directional_contMDiffAt I hU hf hxU _
      (RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i)
  set a : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y ↦ Ring.inverse (RiemannianGradient.gramOp τ eb y) (c y)
  have ha : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 a x := by
    simpa only [a] using
      RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas τ eb I hx hc
  have hframe : ∀ i, ContMDiffAt I I.tangent 1
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x := fun i ↦
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hsum : ContMDiffAt I I.tangent 1
      (fun y ↦ ((∑ i, a y i • RiemannianGradient.frame τ eb i y : TangentSpace I y) :
        TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (contMDiffAt_pi_space.1 ha i).smul_section (hframe i)
  have hEq : ∀ y ∈ τ.baseSet,
      grad I f y = ∑ j, a y j • RiemannianGradient.frame τ eb j y := by
    intro y hy
    apply RiemannianGradient.eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← mvfderiv_eq_inner_grad I f y (RiemannianGradient.frame τ eb i y)]
    rw [sum_inner]
    have hterm : ∀ j, ⟪a y j • RiemannianGradient.frame τ eb j y,
        RiemannianGradient.frame τ eb i y⟫ =
        RiemannianGradient.gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
      ← RiemannianGradient.gramOp_apply τ eb y (a y) i]
    have hsolve : RiemannianGradient.gramOp τ eb y (a y) = c y := by
      have h1 : ((RiemannianGradient.gramOp τ eb y) *
          Ring.inverse (RiemannianGradient.gramOp τ eb y)) (c y)
          = (1 : (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (RiemannianGradient.isUnit_gramOp τ eb hy)]
      exact h1
    simpa only [c] using (congrFun hsolve i).symm
  have hgrad : ContMDiffAt I I.tangent 1
      (fun y ↦ (grad I f y : TangentBundle I M)) x := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (TotalSpace.mk' E y) (hEq y hy)
  exact hgrad

/-- C2 regularity of the literal representative in a C2 chart gives C1
regularity of the SAME original scalar's metric gradient on the chart source. -/
theorem chart_gradient {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : OpenPartialHomeomorph M P)
    (hc : ContMDiffOn I 𝓘(ℝ, P) 2 c c.source)
    (f : M → ℝ) (hf : ContDiffOn ℝ 2 (f ∘ c.symm) c.target)
    (p : M) (hp : p ∈ c.source) :
    ContMDiffAt I I.tangent 1 (T% (grad I f)) p := by
  have hcomp := hf.contMDiffOn.comp hc (fun _ hq ↦ c.map_source hq)
  have hphys : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f c.source := by
    apply hcomp.congr
    intro q hq
    simp only [Function.comp_apply, c.left_inv hq]
  exact grad_contMDiffAt I c.open_source hphys hp


end SteklovLean.LocalMetricGradient


/-- info: 'SteklovLean.LocalMetricGradient.directional_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalMetricGradient.directional_contMDiffAt

/-- info: 'SteklovLean.LocalMetricGradient.grad_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalMetricGradient.grad_contMDiffAt

/-- info: 'SteklovLean.LocalMetricGradient.chart_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalMetricGradient.chart_gradient
