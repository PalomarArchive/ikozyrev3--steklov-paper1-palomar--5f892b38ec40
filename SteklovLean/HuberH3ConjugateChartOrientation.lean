module

public import SteklovLean.HuberH3ConstructedAtlasOrientation
public import SteklovLean.HuberH3CoordinateDeterminants
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

/-! Transfer the positive determinant of source extended-chart transitions
through one fixed change of model coordinates. -/

noncomputable section
open Manifold
open Module
open scoped ContDiff
set_option autoImplicit false

namespace SteklovLean.HuberH3ConjugateChartOrientation

open SteklovLean.HuberH3CoordinateDeterminants
open SteklovLean.HuberH3ConstructedAtlasOrientation

theorem conjugate_transition_det_pos
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (A : V ≃L[ℝ] W) (f : V → V) (x : V)
    (hf : DifferentiableAt ℝ f x)
    (hdet : 0 < coordinateDeterminant bV bV
      (fderiv ℝ f x).toLinearMap) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y : W => A (f (A.symm y))) (A x)).toLinearMap := by
  have hleft : DifferentiableAt ℝ (fun y : V => A (f y)) x :=
    A.differentiableAt.comp x hf
  have hAderiv : fderiv ℝ (fun y : V => A y) (f x) = A.toContinuousLinearMap := by
    simpa using (A.toContinuousLinearMap.hasFDerivAt).fderiv
  have hAinvderiv : fderiv ℝ (fun y : W => A.symm y) (A x) =
      A.symm.toContinuousLinearMap := by
    simpa using (A.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hderivLeft : fderiv ℝ (fun y : V => A (f y)) x =
      A.toContinuousLinearMap.comp (fderiv ℝ f x) := by
    change fderiv ℝ (A ∘ f) x = _
    rw [fderiv_comp x A.differentiableAt hf]
    rw [hAderiv]
  have hpoint : A.symm (A x) = x := A.symm_apply_apply x
  have hleftAt : DifferentiableAt ℝ (fun y : V => A (f y)) (A.symm (A x)) := by
    simpa [hpoint] using hleft
  have hderivLeftAt : fderiv ℝ (fun y : V => A (f y)) (A.symm (A x)) =
      A.toContinuousLinearMap.comp (fderiv ℝ f x) := by
    simpa [hpoint] using hderivLeft
  have hderiv : fderiv ℝ (fun y : W => A (f (A.symm y))) (A x) =
      A.toContinuousLinearMap.comp
        ((fderiv ℝ f x).comp A.symm.toContinuousLinearMap) := by
    change fderiv ℝ ((fun y : V => A (f y)) ∘ A.symm) (A x) = _
    rw [fderiv_comp (A x) hleftAt A.symm.differentiableAt]
    rw [hderivLeftAt, hAinvderiv]
    simp [ContinuousLinearMap.comp_assoc]
  let a := coordinateDeterminant bV bW A.toContinuousLinearMap.toLinearMap
  let ai := coordinateDeterminant bW bV A.symm.toContinuousLinearMap.toLinearMap
  have hinv : ai * a = 1 := by
    have hlin : A.symm.toContinuousLinearMap.toLinearMap.comp
        A.toContinuousLinearMap.toLinearMap = LinearMap.id := by
      ext y
      simp
    have hdetId := congrArg (coordinateDeterminant bV bV) hlin
    rw [coordinateDeterminant_comp bV bW bV
      A.symm.toContinuousLinearMap.toLinearMap
      A.toContinuousLinearMap.toLinearMap] at hdetId
    simpa [a, ai, coordinateDeterminant, LinearMap.toMatrix_id] using hdetId
  rw [hderiv, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp,
    coordinateDeterminant_comp bW bV bW
      A.toContinuousLinearMap.toLinearMap
      ((fderiv ℝ f x).toLinearMap.comp A.symm.toContinuousLinearMap.toLinearMap),
    coordinateDeterminant_comp bW bV bV
      (fderiv ℝ f x).toLinearMap A.symm.toContinuousLinearMap.toLinearMap]
  have hcancel : a * ai = 1 := by rw [mul_comm a ai, hinv]
  have hcancelProduct : a *
      (coordinateDeterminant bV bV (fderiv ℝ f x).toLinearMap * ai) =
        coordinateDeterminant bV bV (fderiv ℝ f x).toLinearMap := by
    calc
      a * (coordinateDeterminant bV bV (fderiv ℝ f x).toLinearMap * ai) =
          coordinateDeterminant bV bV (fderiv ℝ f x).toLinearMap * (a * ai) := by ring
      _ = coordinateDeterminant bV bV (fderiv ℝ f x).toLinearMap := by rw [hcancel, mul_one]
  rw [hcancelProduct]
  exact hdet

theorem source_extended_transition_conjugate_det_pos
    {E H W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Basis (Fin 2) ℝ E) (bW : Basis (Fin 2) ℝ W)
    (A : E ≃L[ℝ] W)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (c d : M) (x : E)
    (hx : x ∈ ((extChartAt I c).symm.trans (extChartAt I d)).source) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y : W => A (extChartAt I d
        ((extChartAt I c).symm (A.symm y)))) (A x)).toLinearMap := by
  obtain ⟨htransition, hdet⟩ := hsource c d x hx
  exact conjugate_transition_det_pos bE bW A
    (fun y => extChartAt I d ((extChartAt I c).symm y)) x htransition hdet

/-- Transfer the article's positive source orientation back through a fixed
linear model change. The two coordinate bases stay explicit, and the target
transitions are those of the original model `I`. -/
theorem positive_ext_chart_transitions_of_transferred_model
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (A : E ≃L[ℝ] F)
    (bE : Basis (Fin 2) ℝ E) (bF : Basis (Fin 2) ℝ F)
    (hsource : PositiveExtChartTransitions
      (I := I.transContinuousLinearEquiv A) (M := M) bF) :
    PositiveExtChartTransitions (I := I) (M := M) bE := by
  intro c d y hy
  have hy' : A y ∈
      ((extChartAt (I.transContinuousLinearEquiv A) c).symm.trans
        (extChartAt (I.transContinuousLinearEquiv A) d)).source := by
    have hyParts : y ∈ (extChartAt I c).target ∧
        (extChartAt I c).symm y ∈ (extChartAt I d).source := by
      simpa only [PartialEquiv.trans_source, PartialEquiv.symm_source,
        Set.mem_inter_iff, Set.mem_preimage] using hy
    rw [PartialEquiv.trans_source]
    simp only [Set.mem_inter_iff, Set.mem_preimage, PartialEquiv.symm_source]
    constructor
    · rw [I.extChartAt_transContinuousLinearEquiv_target]
      exact Set.mem_preimage.mpr (by simpa using hyParts.1)
    · have hsourceD :
          (extChartAt (I.transContinuousLinearEquiv A) d).source =
            (extChartAt I d).source := by
        simp only [extChartAt, OpenPartialHomeomorph.extend_source]
      rw [I.coe_extChartAt_transContinuousLinearEquiv_symm,
        Function.comp_apply, A.symm_apply_apply, hsourceD]
      exact hyParts.2
  obtain ⟨htransition, hdet⟩ := hsource c d (A y) hy'
  have hpos := conjugate_transition_det_pos bF bE A.symm
    (fun x : F => extChartAt (I.transContinuousLinearEquiv A) d
      ((extChartAt (I.transContinuousLinearEquiv A) c).symm x))
    (A y) htransition hdet
  have hfun : (fun x : E => extChartAt I d ((extChartAt I c).symm x)) =
      fun x : E => A.symm (extChartAt (I.transContinuousLinearEquiv A) d
        ((extChartAt (I.transContinuousLinearEquiv A) c).symm (A x))) := by
    funext x
    simp only [I.coe_extChartAt_transContinuousLinearEquiv,
      I.coe_extChartAt_transContinuousLinearEquiv_symm,
      Function.comp_apply, A.symm_apply_apply, A.apply_symm_apply]
  have hderiv : DifferentiableAt ℝ
      (fun x : E => extChartAt I d ((extChartAt I c).symm x)) y := by
    rw [hfun]
    exact A.symm.differentiableAt.comp y
      (htransition.comp y A.differentiableAt)
  refine ⟨hderiv, ?_⟩
  rw [hfun]
  simpa only [A.symm_symm, A.symm_apply_apply] using hpos

end SteklovLean.HuberH3ConjugateChartOrientation

section AxiomCheck
/-- info: 'SteklovLean.HuberH3ConjugateChartOrientation.conjugate_transition_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ConjugateChartOrientation.conjugate_transition_det_pos

/-- info: 'SteklovLean.HuberH3ConjugateChartOrientation.source_extended_transition_conjugate_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ConjugateChartOrientation.source_extended_transition_conjugate_det_pos

/-- info: 'SteklovLean.HuberH3ConjugateChartOrientation.positive_ext_chart_transitions_of_transferred_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ConjugateChartOrientation.positive_ext_chart_transitions_of_transferred_model
end AxiomCheck
