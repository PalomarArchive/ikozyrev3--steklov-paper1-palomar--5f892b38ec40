module

public import SteklovLean.ModelLocalizationLeibniz
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! Actual parameter-slice jets and uniform compact smallness from joint smoothness. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.CompactParameterJets

def jointD (F : ℝ × ℂ → ℂ) (v : ℂ) (p : ℝ × ℂ) : ℂ := fderiv ℝ F p (0,v)

theorem smooth_jointD {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (v : ℂ) :
    ContDiff ℝ ∞ (jointD F v) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- Joint derivative in (0,v) is EXACTLY the actual spatial slice derivative. -/
theorem slice_derivative {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (z v : ℂ) :
    fderiv ℝ (fun y : ℂ ↦ F (t,y)) z v = jointD F v (t,z) := by
  have hd := (hF.differentiable (by simp) (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have he := congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D v) hd.fderiv
  simpa [jointD, Function.comp_def] using! he

theorem zero_jointD {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hz : ∀ z : ℂ, F (0,z)=0) (v z : ℂ) : jointD F v (0,z) = 0 := by
  rw [← slice_derivative hF]
  have he : (fun y : ℂ ↦ F (0,y)) = (fun _ ↦ (0:ℂ)) := funext hz
  rw [he,fderiv_const_apply,zero_apply]

/-- Actual joint continuity and the compact tube lemma give uniform smallness,
without a pointwise-to-uniform inference or a presumed derivative estimate. -/
theorem uniform_zero {F : ℝ × ℂ → ℂ} (hF : Continuous F) (hz : ∀ z : ℂ, F (0,z)=0)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, ‖F (t,z)‖ < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  have ht : ‖F (0,z)‖ < ε := by simpa [hz z] using hε
  exact (isOpen_lt hF.norm continuous_const).mem_nhds ht

/-- All actual first/twice same-direction slice jets become uniformly small
on a fixed compact when the jointly smooth family is identically zero at t=0. -/
theorem uniform_two_jets {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hz : ∀ z : ℂ, F (0,z)=0) {K : Set ℂ} (hK : IsCompact K) (v : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K,
      ‖F (t,z)‖ < ε ∧ ‖fderiv ℝ (fun y : ℂ ↦ F (t,y)) z v‖ < ε ∧
      ‖fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun a : ℂ ↦ F (t,a)) y v) z v‖ < ε := by
  have hD := smooth_jointD hF v
  have hzD : ∀ z : ℂ, jointD F v (0,z)=0 := fun z ↦ zero_jointD hF hz v z
  have hDD := smooth_jointD hD v
  have hzDD : ∀ z : ℂ, jointD (jointD F v) v (0,z)=0 := fun z ↦ zero_jointD hD hzD v z
  filter_upwards [uniform_zero hF.continuous hz hK hε,
    uniform_zero hD.continuous hzD hK hε,
    uniform_zero hDD.continuous hzDD hK hε] with t h0 h1 h2 z hz
  refine ⟨h0 z hz,?_,?_⟩
  · rw [slice_derivative hF]
    exact h1 z hz
  · have he : (fun y : ℂ ↦ fderiv ℝ (fun a : ℂ ↦ F (t,a)) y v) =
        (fun y : ℂ ↦ jointD F v (t,y)) := funext (fun y ↦ slice_derivative hF t y v)
    rw [he,slice_derivative hD]
    exact h2 z hz
end SteklovLean.CompactParameterJets
/-- info: 'SteklovLean.CompactParameterJets.slice_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactParameterJets.slice_derivative
/-- info: 'SteklovLean.CompactParameterJets.zero_jointD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactParameterJets.zero_jointD
/-- info: 'SteklovLean.CompactParameterJets.uniform_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactParameterJets.uniform_zero
/-- info: 'SteklovLean.CompactParameterJets.uniform_two_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactParameterJets.uniform_two_jets
