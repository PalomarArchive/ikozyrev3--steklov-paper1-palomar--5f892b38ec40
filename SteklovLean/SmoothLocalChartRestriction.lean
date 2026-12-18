module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-! A local inverse at one point can be restricted to a genuine smooth chart
when the forward map is smooth on an open domain. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.SmoothLocalChartRestriction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Keep the original smooth domain and only points with invertible derivative.
The inverse is then smooth on its entire open target. -/
theorem exists_smooth_restriction {f : E → E} {W : Set E} {a : E}
    (hW : IsOpen W) (ha : a ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (e : OpenPartialHomeomorph E E) (he : (e : E → E) = f) (hea : a ∈ e.source)
    (A : E ≃L[ℝ] E) (hd : HasFDerivAt f (A : E →L[ℝ] E) a) :
    ∃ φ : OpenPartialHomeomorph E E,
      (φ : E → E) = f ∧ a ∈ φ.source ∧ φ.source ⊆ W ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  let V := W ∩ (fderiv ℝ f) ⁻¹' {L : E →L[ℝ] E | IsUnit L}
  have hdf : ContinuousOn (fderiv ℝ f) W :=
    (hf.fderiv_of_isOpen (m := ∞) hW (by simp)).continuousOn
  have hV : IsOpen V := hdf.isOpen_inter_preimage hW Units.isOpen
  have haV : a ∈ V := by
    refine ⟨ha, ?_⟩
    change IsUnit (fderiv ℝ f a)
    rw [hd.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
    exact A.bijective
  let φ := e.restrOpen V hV
  have hφ : (φ : E → E) = f := he
  have hsub : φ.source ⊆ W := fun x hx => hx.2.1
  have hforward : ContDiffOn ℝ ∞ φ φ.source := by
    rw [hφ]
    exact hf.mono hsub
  refine ⟨φ, hφ, ⟨hea, haV⟩, hsub, hforward, ?_⟩
  intro y hy
  have hx : φ.symm y ∈ φ.source := φ.map_target hy
  have hunit : IsUnit (fderiv ℝ f (φ.symm y)) := hx.2.2
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let B : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (φ.symm y))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hsm : ContDiffAt ℝ ∞ φ (φ.symm y) :=
    hforward.contDiffAt (φ.open_source.mem_nhds hx)
  have hdB : HasFDerivAt φ (B : E →L[ℝ] E) (φ.symm y) := by
    rw [hφ]
    exact ((hf.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt
  exact (φ.contDiffAt_symm hy hdB hsm).contDiffWithinAt

end SteklovLean.SmoothLocalChartRestriction

/-- info: 'SteklovLean.SmoothLocalChartRestriction.exists_smooth_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothLocalChartRestriction.exists_smooth_restriction
