module

public import SteklovLean.TransferredChartTransition
public import SteklovLean.FiniteCapOpenDisks

@[expose] public section

/-! Change chart coordinates by fixed linear equivalences, retaining smooth overlaps. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SteklovLean.ChartLinearCoordinates
variable {E F E' F' Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace Z]

def changeCoordinates (e : OpenPartialHomeomorph Z E) (A : E ≃L[ℝ] E') :
    OpenPartialHomeomorph Z E' := e.trans A.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem changeCoordinates_source (e : OpenPartialHomeomorph Z E) (A : E ≃L[ℝ] E') :
    (changeCoordinates e A).source = e.source := by simp [changeCoordinates]

@[simp] theorem changeCoordinates_refl (e : OpenPartialHomeomorph Z E) :
    changeCoordinates e (ContinuousLinearEquiv.refl ℝ E) = e := by
  change e.trans (OpenPartialHomeomorph.refl E) = e
  exact e.trans_refl

/-- Independent fixed linear coordinate changes preserve the proved smooth
transition on its actual transformed overlap. -/
theorem contDiffOn_transition (e : OpenPartialHomeomorph Z E) (f : OpenPartialHomeomorph Z F)
    (A : E ≃L[ℝ] E') (B : F ≃L[ℝ] F')
    (h : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source) :
    ContDiffOn ℝ ∞ ((changeCoordinates e A).symm.trans (changeCoordinates f B))
      ((changeCoordinates e A).symm.trans (changeCoordinates f B)).source := by
  have hm : MapsTo A.symm
      ((changeCoordinates e A).symm.trans (changeCoordinates f B)).source
      (e.symm.trans f).source := by
    intro y hy
    exact ⟨hy.1.2,hy.2.1⟩
  exact B.contDiff.comp_contDiffOn (h.comp A.symm.contDiff.contDiffOn hm)

/-- The fixed common coordinate model for Cartesian caps is the ordinary pair plane. -/
def capCoordinates : WithLp 2 (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := ℝ) (β := ℝ)

end SteklovLean.ChartLinearCoordinates

/-- info: 'SteklovLean.ChartLinearCoordinates.contDiffOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLinearCoordinates.contDiffOn_transition
