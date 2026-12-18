module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! # Pullback of an ordinary closed one-form

The chain and product rules, together with symmetry of the actual second
derivative of a C2 map, prove preservation of closedness. The map need not
be injective and the domains need not be simply connected.
-/
noncomputable section
open scoped ContDiff
namespace SteklovLean.ClosedFormPullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The usual differential pullback of an ordinary one-form. -/
def pullback (P : E → F) (W : F → F →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℝ :=
  (W (P x)).comp (fderiv ℝ P x)

/-- A C2 map pulls back a C1 form to a C1 form locally. -/
theorem contDiffAt_pullback {P : E → F} {W : F → F →L[ℝ] ℝ} {x : E}
    (hP : ContDiffAt ℝ 2 P x) (hW : ContDiffAt ℝ 1 W (P x)) :
    ContDiffAt ℝ 1 (pullback P W) x :=
  (hW.comp x (hP.of_le (by norm_num))).clm_comp (hP.fderiv_right (by norm_num))

/-- Closedness is preserved by the actual differential pullback. -/
theorem fderiv_pullback_symmetric {P : E → F} {W : F → F →L[ℝ] ℝ} {x : E}
    (hP : ContDiffAt ℝ 2 P x) (hW : DifferentiableAt ℝ W (P x))
    (hclosed : ∀ v w, fderiv ℝ W (P x) v w = fderiv ℝ W (P x) w v)
    (v w : E) :
    fderiv ℝ (pullback P W) x v w = fderiv ℝ (pullback P W) x w v := by
  have hP' := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hW.hasFDerivAt.comp x (hP.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hP'.hasFDerivAt
  have he := (h.congr_of_eventuallyEq (f₁ := pullback P W) (Filter.Eventually.of_forall
    (fun _ ↦ rfl))).fderiv
  rw [he]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hclosed, hP.isSymmSndFDerivAt (by norm_num) v w]

end SteklovLean.ClosedFormPullback

/-- info: 'SteklovLean.ClosedFormPullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosedFormPullback.pullback

/-- info: 'SteklovLean.ClosedFormPullback.contDiffAt_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosedFormPullback.contDiffAt_pullback

/-- info: 'SteklovLean.ClosedFormPullback.fderiv_pullback_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClosedFormPullback.fderiv_pullback_symmetric
