module

public import SteklovLean.SelectedBoundaryCircleRims

@[expose] public section

/-! The same selected circles cover every actual boundary point in normalized angles. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.SelectedBoundaryCircleCoverage
open SelectedBoundaryCircleRims
variable {B : Type*} [TopologicalSpace B]

theorem exists_normalized_parameter
    (T : ConnectedComponents B → ℝ) (hT : ∀ d, 0 < T d)
    (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d)) (b : B) :
    ∃ (d : ConnectedComponents B) (θ : ℝ),
      (H d ((T d / (2*Real.pi)*θ : ℝ) : AddCircle (T d))).val = b := by
  let d := ConnectedComponents.mk b
  let b' : connectedComponent (representative d) := (fiberHomeomorph d) ⟨b,rfl⟩
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective ((H d).symm b')
  have hk : T d / (2*Real.pi) ≠ 0 := ne_of_gt (div_pos (hT d) (by positivity))
  refine ⟨d,t/(T d/(2*Real.pi)),?_⟩
  have he : T d/(2*Real.pi)*(t/(T d/(2*Real.pi))) = t := by field_simp [ne_of_gt (hT d)]
  rw [he,ht,Homeomorph.apply_symm_apply]
  rfl
end SteklovLean.SelectedBoundaryCircleCoverage

/-- info: 'SteklovLean.SelectedBoundaryCircleCoverage.exists_normalized_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SelectedBoundaryCircleCoverage.exists_normalized_parameter
