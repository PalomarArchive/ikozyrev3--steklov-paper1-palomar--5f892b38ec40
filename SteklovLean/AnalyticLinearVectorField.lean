module

public import SteklovLean.AnalyticZeroJetBounds

@[expose] public section

/-! # Linear vector fields preserve analytic vanishing first jets

The differential is the actual real Frechet derivative. These operators are
used to represent physical radial and angular differentiation at infinity.
-/
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace SteklovLean.AnalyticLinearVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate along the genuine linear vector field `z ↦ A z`. -/
def act (A : ℂ →L[ℝ] ℂ) (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z (A z)

/-- Linear vector field differentiation preserves real analyticity on an
open disk and the actual vanishing first jet at the center. -/
theorem preserves_zero_jet (A : ℂ →L[ℝ] ℂ) {f : ℂ → E} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hd : fderiv ℝ f 0 = 0) :
    AnalyticOnNhd ℝ (act A f) (ball 0 R) ∧ act A f 0 = 0 ∧
      HasFDerivAt (act A f) (0 : ℂ →L[ℝ] E) 0 := by
  have hdf := hf.fderiv_of_isOpen isOpen_ball
  have ha : AnalyticOnNhd ℝ (act A f) (ball 0 R) := by
    intro z hz
    exact ((ContinuousLinearMap.apply ℝ E).analyticAt_bilinear (A z, fderiv ℝ f z)).comp
      (f := fun w ↦ (A w, fderiv ℝ f w))
      ((A.analyticAt z).prod (hdf z hz))
  have h0 : (0 : ℂ) ∈ ball 0 R := by simpa using hR
  have hh := (hdf 0 h0).differentiableAt.hasFDerivAt.clm_apply (A.hasFDerivAt (x := 0))
  refine ⟨ha, by simp [act], ?_⟩
  convert! hh using 1
  simp [hd]

end SteklovLean.AnalyticLinearVectorField

/-- info: 'SteklovLean.AnalyticLinearVectorField.act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticLinearVectorField.act

/-- info: 'SteklovLean.AnalyticLinearVectorField.preserves_zero_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AnalyticLinearVectorField.preserves_zero_jet
