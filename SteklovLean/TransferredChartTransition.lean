module

public import SteklovLean.OriginalInteriorSmoothChart
public import SteklovLean.PhysicalOriginalChartTransfer

@[expose] public section

/-! Exact and smooth transitions between charts transferred by one injection. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.TransferredChartTransition
abbrev Plane := ℝ × ℝ
variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z]
  (j : M → Z) (a b : OpenPartialHomeomorph M Plane)
  (A B : OpenPartialHomeomorph Z Plane)
  (hAs : A.source = j '' a.source) (hAt : A.target = a.target)
  (hAr : ∀ x ∈ a.source, A (j x) = a x)

include hAs hAt hAr

/-- A transferred chart has the literal transported original inverse. -/
theorem inverse_reading {y : Plane} (hy : y ∈ A.target) : A.symm y = j (a.symm y) := by
  have hya : y ∈ a.target := hAt ▸ hy
  have hx := a.mapsTo_symm hya
  have hj : j (a.symm y) ∈ A.source := hAs ▸ ⟨a.symm y,hx,rfl⟩
  have he : A (j (a.symm y)) = y := (hAr _ hx).trans (a.right_inv hya)
  exact (congrArg A.symm he.symm).trans (A.left_inv hj)

variable (hj : Function.Injective j) (hBs : B.source = j '' b.source)
  (hBr : ∀ x ∈ b.source, B (j x) = b x)
include hAs hAt hAr hj hBs hBr

/-- Both the overlap and the coordinate values reduce to the original charts. -/
theorem transition_reading {y : Plane} (hy : y ∈ (A.symm.trans B).source) :
    y ∈ a.target ∧ a.symm y ∈ b.source ∧
    (A.symm.trans B) y = b (a.symm y) := by
  have hi := inverse_reading j a A hAs hAt hAr hy.1
  have hz : A.symm y ∈ B.source := hy.2
  rw [hBs] at hz
  obtain ⟨x,hx,he⟩ := hz
  have hxa : x = a.symm y := hj (he.trans hi)
  have ha : a.symm y ∈ b.source := hxa ▸ hx
  refine ⟨hAt ▸ hy.1,ha,?_⟩
  change B (A.symm y) = b (a.symm y)
  rw [hi,hBr _ ha]

/-- Smoothness comes from the original manifold charts, not from a presumed
smooth structure on the attached space. -/
theorem contDiffOn_transition {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (ha : ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target)
    (hb : ContMDiffOn I 𝓘(ℝ,Plane) ∞ b b.source) :
    ContDiffOn ℝ ∞ (A.symm.trans B) (A.symm.trans B).source := by
  have hr := fun y hy => transition_reading j a b A B hAs hAt hAr hj hBs hBr (y := y) hy
  exact (hb.comp (ha.mono (fun y hy => (hr y hy).1))
    (fun y hy => (hr y hy).2.1)).contDiffOn.congr (fun y hy => (hr y hy).2.2)
end SteklovLean.TransferredChartTransition

/-- info: 'SteklovLean.TransferredChartTransition.contDiffOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.TransferredChartTransition.contDiffOn_transition
