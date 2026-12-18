module

public import SteklovLean.TransferredChartTransition
public import SteklovLean.OriginalInteriorSmoothChart
public import SteklovLean.PhysicalOriginalChartTransfer
public import SteklovLean.FinitePhysicalBoundaryCaps

@[expose] public section

/-! Original geometric interior points have actual smooth charts and transfers. -/
noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.ConformalOriginalInteriorCharts
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps

/-- Fixed linear coordinates identify the original two-dimensional model with
ordinary pairs of real numbers, without changing its smooth structure. -/
def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
  (A : E ≃L[ℝ] (ℝ × ℝ)) {L : ℕ} (R : Fin L → ℝ)
  (rim : I.boundary X ≃ₜ RimFamily R)

include A

/-- Construct an original interior chart and its attached transfer while
retaining the exact ext-chart source, target and coordinate-map readings. -/
theorem exists_chart_with_reading (x : X) (hx : I.IsInteriorPoint x) :
    ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
      x ∈ orig.source ∧
      orig.source ⊆ (range (Subtype.val : I.boundary X → X))ᶜ ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
      ∃ k : OpenPartialHomeomorph
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
            (boundaryToCaps R rim)) (ℝ × ℝ),
        k.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
          (boundaryToCaps R rim) '' orig.source ∧
        k.target = orig.target ∧
        oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
          (boundaryToCaps R rim) x ∈ k.source ∧
        (∀ y ∈ orig.source, k (oldInclusion
          (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
          (boundaryToCaps R rim) y) = orig y) ∧
      orig.source = (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
      orig.target = A.symm ⁻¹' interior (extChartAt I x).target ∧
      (orig : X → ℝ × ℝ) = A ∘ extChartAt I x ∧
      (orig.symm : ℝ × ℝ → X) = (extChartAt I x).symm ∘ A.symm := by
  obtain ⟨orig,hxorig,hsource,hsmooth,hinv,hsourceEq,htargetEq,hforward,hinverse⟩ :=
    OriginalInteriorSmoothChart.exists_chart_in_coordinates_with_reading I A x hx
  have hsource' : orig.source ⊆ (range (Subtype.val : I.boundary X → X))ᶜ := by
    intro y hy
    rintro ⟨b, rfl⟩
    exact ((I.isInteriorPoint_iff_not_isBoundaryPoint b.val).mp (hsource hy)) b.property
  obtain ⟨k,hkSource,hkTarget,hxk,hkRead⟩ :=
    PhysicalOriginalChartTransfer.exists_chart
      (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
      (boundaryToCaps R rim)
      (I.isClosed_boundary (n := ∞) (by simp)).isClosedEmbedding_subtypeVal
      (boundaryToCaps_closedEmbedding R rim) orig hsource' x hxorig
  exact ⟨orig,hxorig,hsource',hsmooth,hinv,k,hkSource,hkTarget,hxk,hkRead,
    hsourceEq,htargetEq,hforward,hinverse⟩

/-- Construct both the original smooth chart and its exact transfer at every
original interior point. No original chart or target chart is supplied. -/
theorem exists_chart (x : X) (hx : I.IsInteriorPoint x) :
    ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
      x ∈ orig.source ∧
      orig.source ⊆ (range (Subtype.val : I.boundary X → X))ᶜ ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
      ∃ k : OpenPartialHomeomorph
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
        k.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
          (boundaryToCaps R rim) '' orig.source ∧ k.target = orig.target ∧
        oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X)) (boundaryToCaps R rim) x ∈ k.source ∧
        ∀ y ∈ orig.source, k (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
          (boundaryToCaps R rim) y) = orig y := by
  obtain ⟨orig,hxorig,hsource,hsmooth,hinv⟩ :=
    OriginalInteriorSmoothChart.exists_chart_in_coordinates I A x hx
  have hsource' : orig.source ⊆ (range (Subtype.val : I.boundary X → X))ᶜ := by
    intro y hy
    rintro ⟨b, rfl⟩
    exact ((I.isInteriorPoint_iff_not_isBoundaryPoint b.val).mp (hsource hy)) b.property
  refine ⟨orig,hxorig,hsource',hsmooth,hinv,?_⟩
  exact PhysicalOriginalChartTransfer.exists_chart
    (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X)) (boundaryToCaps R rim)
    (I.isClosed_boundary (n := ∞) (by simp)).isClosedEmbedding_subtypeVal
    (boundaryToCaps_closedEmbedding R rim) orig hsource' x hxorig

omit A

/-- Transferred original interior charts are smoothly compatible on the actual
attached carrier; only their already constructed original smoothness is used. -/
theorem transfers_compatible
    (orig orig' : OpenPartialHomeomorph X (ℝ × ℝ))
    (k k' : OpenPartialHomeomorph
      (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X)) (boundaryToCaps R rim)) (ℝ × ℝ))
    (hks : k.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
      (boundaryToCaps R rim) '' orig.source) (hkt : k.target = orig.target)
    (hkr : ∀ y ∈ orig.source, k (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
      (boundaryToCaps R rim) y) = orig y)
    (hks' : k'.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
      (boundaryToCaps R rim) '' orig'.source)
    (hkr' : ∀ y ∈ orig'.source, k' (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X))
      (boundaryToCaps R rim) y) = orig' y)
    (hInv : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target)
    (hSmooth : ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig' orig'.source) :
    ContDiffOn ℝ ∞ (k.symm.trans k') (k.symm.trans k').source := by
  exact TransferredChartTransition.contDiffOn_transition
    (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(I.boundary X,X)) (boundaryToCaps R rim))
    orig orig' k k' hks hkt hkr
    (oldInclusion_injective _ _ (boundaryToCaps_injective R rim)) hks' hkr' I hInv hSmooth

end SteklovLean.ConformalOriginalInteriorCharts

/-- info: 'SteklovLean.ConformalOriginalInteriorCharts.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalInteriorCharts.exists_chart

/-- info: 'SteklovLean.ConformalOriginalInteriorCharts.exists_chart_with_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalInteriorCharts.exists_chart_with_reading

/-- info: 'SteklovLean.ConformalOriginalInteriorCharts.transfers_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalInteriorCharts.transfers_compatible
