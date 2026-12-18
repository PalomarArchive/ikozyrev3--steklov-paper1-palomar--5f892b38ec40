module

public import SteklovLean.ConformalExtendedMetricTensor

@[expose] public section

/-! Literal restricted coordinate charts for the already constructed region metrics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff
namespace SteklovLean.OpenRegionMetricCharts
abbrev Plane := ℝ × ℝ
open ConformalExtendedMetricTensor

/-- The actual Cartesian chart of regionMetric, with its original atlas. -/
def chart (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) : OpenPartialHomeomorph U Plane := by
  letI := regionChartedSpace U hU hne
  exact chartAt Plane ⟨hne.choose,hne.choose_spec⟩

@[simp] theorem chart_apply (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (p : U) :
    chart U hU hne p = p.val := rfl

@[simp] theorem chart_source (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    (chart U hU hne).source = univ := rfl

@[simp] theorem chart_target (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    (chart U hU hne).target = U := by
  change (Subtype.val : U → Plane) '' univ = U
  rw [image_univ,Subtype.range_coe]

def restriction (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (V : Set Plane) (hV : IsOpen V) : OpenPartialHomeomorph U Plane :=
  (chart U hU hne).restrOpen (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val)

@[simp] theorem restriction_apply (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (V : Set Plane) (hV : IsOpen V) (p : U) : restriction U hU hne V hV p = p.val := rfl

theorem restriction_target (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (V : Set Plane) (hV : IsOpen V) (hVU : V ⊆ U) :
    (restriction U hU hne V hV).target = V := by
  ext p
  have hread (hp : p ∈ U) : ((chart U hU hne).symm p).val = p := by
    exact (chart U hU hne).right_inv (by rw [chart_target]; exact hp)
  constructor
  · intro hp
    have hpU : p ∈ U := by
      have hh := hp.1
      rwa [chart_target] at hh
    have hh : ((chart U hU hne).symm p).val ∈ V := hp.2
    rwa [hread hpU] at hh
  · intro hp
    refine ⟨?_,?_⟩
    · change p ∈ (chart U hU hne).target
      rw [chart_target]; exact hVU hp
    · change ((chart U hU hne).symm p).val ∈ V
      rw [hread (hVU hp)]; exact hp

theorem restriction_smooth (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (V : Set Plane) (hV : IsOpen V) :
    letI := regionChartedSpace U hU hne
    letI := regionIsManifold U hU hne
    ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞
      (restriction U hU hne V hV) (restriction U hU hne V hV).source ∧
    ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞
      (restriction U hU hne V hV).symm (restriction U hU hne V hV).target := by
  letI := regionChartedSpace U hU hne
  letI := regionIsManifold U hU hne
  have hm : chart U hU hne ∈ atlas Plane U := chart_mem_atlas _ _
  exact ⟨(contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) hm)).mono
      (fun _ hp => hp.1),
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) hm)).mono
      (fun _ hp => hp.1)⟩

theorem mfderiv_val (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (p : U) :
    letI := regionChartedSpace U hU hne
    letI := regionIsManifold U hU hne
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (Subtype.val : U → Plane) p =
      ContinuousLinearMap.id ℝ Plane := by
  letI := regionChartedSpace U hU hne
  letI := regionIsManifold U hU hne
  exact mfderiv_extChartAt_self (I := 𝓘(ℝ,Plane)) (x := p)
end SteklovLean.OpenRegionMetricCharts

/-- info: 'SteklovLean.OpenRegionMetricCharts.restriction_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenRegionMetricCharts.restriction_smooth
/-- info: 'SteklovLean.OpenRegionMetricCharts.mfderiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenRegionMetricCharts.mfderiv_val
