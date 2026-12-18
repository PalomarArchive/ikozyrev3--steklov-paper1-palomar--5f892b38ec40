module

public import SteklovLean.HuberH3ConjugateChartOrientation
public import SteklovLean.ConformalOriginalInteriorCharts
public import SteklovLean.TransferredChartTransition
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

/-! Transfer the article's source-chart determinant to the exact restricted
interior charts used on the old part of the attached atlas. -/

noncomputable section
set_option autoImplicit false
universe u
open Filter Manifold Set Topology
open Module
open scoped ContDiff Topology

namespace SteklovLean.HuberH3OriginalChartOrientationTransfer

open SteklovLean.HuberH3ConstructedAtlasOrientation
open SteklovLean.HuberH3CoordinateDeterminants
open SteklovLean.HuberH3ConjugateChartOrientation

/-- Produce both an exact coordinate reading of the old interior chart and
its chart on the attached carrier. -/
theorem exists_transferred_interior_chart_with_reading
    {E H : Type*} {M C : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (A : E ≃L[ℝ] (ℝ × ℝ))
    (i : C(I.boundary M, M)) (j : C(I.boundary M, C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hboundary : ∀ b, I.IsBoundaryPoint (i b))
    (x : M) (hx : I.IsInteriorPoint x) :
    ∃ orig : OpenPartialHomeomorph M (ℝ × ℝ),
      x ∈ orig.source ∧ orig.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
      orig.source = (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
      orig.target = A.symm ⁻¹' interior (extChartAt I x).target ∧
      (orig : M → ℝ × ℝ) = A ∘ extChartAt I x ∧
      (orig.symm : ℝ × ℝ → M) = (extChartAt I x).symm ∘ A.symm ∧
      ∃ old : OpenPartialHomeomorph (SteklovLean.PhysicalBoundaryCapPushout.attached i j) (ℝ × ℝ),
        old.source = SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j '' orig.source ∧
        old.target = orig.target ∧
        SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j x ∈ old.source ∧
        ∀ y ∈ orig.source, old (SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j y) = orig y := by
  obtain ⟨orig,hxorig,hsource,hsmooth,hinv,hsourceEq,htargetEq,hforward,hinverse⟩ :=
    SteklovLean.OriginalInteriorSmoothChart.exists_chart_in_coordinates_with_reading
      I A x hx
  have hsource' : orig.source ⊆ (range i)ᶜ := by
    intro y hy
    rintro ⟨b, rfl⟩
    exact ((I.isInteriorPoint_iff_not_isBoundaryPoint (i b)).mp (hsource hy)) (hboundary b)
  refine ⟨orig,hxorig,hsource,hsmooth,hinv,hsourceEq,htargetEq,hforward,hinverse,?_⟩
  exact SteklovLean.PhysicalOriginalChartTransfer.exists_chart
    i j hi hj
    orig hsource' x hxorig

theorem restricted_extended_transition_det_pos
    {E H W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Basis (Fin 2) ℝ E) (bW : Basis (Fin 2) ℝ W)
    (A : E ≃L[ℝ] W)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (c d : M) (e₁ e₂ : OpenPartialHomeomorph M W)
    (he₁target : e₁.target = A.symm ⁻¹' interior (extChartAt I c).target)
    (he₁symm : (e₁.symm : W → M) = (extChartAt I c).symm ∘ A.symm)
    (he₂source : e₂.source = (extChartAt I d).source ∩
      (extChartAt I d) ⁻¹' interior (extChartAt I d).target)
    (he₂ : (e₂ : M → W) = A ∘ extChartAt I d)
    {z : W} (hz : z ∈ (e₁.symm.trans e₂).source) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ (e₁.symm.trans e₂) z).toLinearMap := by
  have hpairs : z ∈ e₁.target ∧ e₁.symm z ∈ e₂.source := by
    simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] using hz
  have hx₁ : A.symm z ∈ (extChartAt I c).target := by
    rw [he₁target] at hpairs
    exact interior_subset (Set.mem_preimage.mp hpairs.1)
  have hx₂ : (extChartAt I c).symm (A.symm z) ∈ (extChartAt I d).source := by
    rw [he₁symm, he₂source] at hpairs
    exact hpairs.2.1
  have hsource' : A.symm z ∈ ((extChartAt I c).symm.trans (extChartAt I d)).source := by
    change A.symm z ∈ (extChartAt I c).target ∧
      (extChartAt I c).symm (A.symm z) ∈ (extChartAt I d).source
    exact ⟨hx₁,hx₂⟩
  let τ : W → W := e₁.symm.trans e₂
  let κ : W → W := fun y => A (extChartAt I d ((extChartAt I c).symm (A.symm y)))
  have heq : τ = κ := by
    funext y
    simp [τ, κ, he₁symm, he₂]
  have hderiv : fderiv ℝ τ z = fderiv ℝ κ z := congrArg (fun f => fderiv ℝ f z) heq
  rw [hderiv]
  have hconj := source_extended_transition_conjugate_det_pos
    I bE bW A hsource c d (A.symm z) hsource'
  simpa [κ, A.apply_symm_apply] using hconj

/-- Transfer the source-orientation sign to the transition of two charts
actually transferred along an injective old-carrier inclusion. -/
theorem transferred_restricted_transition_det_pos
    {E H M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace Z]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Basis (Fin 2) ℝ E) (bW : Basis (Fin 2) ℝ (ℝ × ℝ))
    (A : E ≃L[ℝ] (ℝ × ℝ))
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → Z) (hj : Function.Injective j)
    (c d : M) (orig₁ orig₂ : OpenPartialHomeomorph M (ℝ × ℝ))
    (old₁ old₂ : OpenPartialHomeomorph Z (ℝ × ℝ))
    (h₁target : old₁.target = orig₁.target)
    (h₁source : old₁.source = j '' orig₁.source)
    (h₁read : ∀ y ∈ orig₁.source, old₁ (j y) = orig₁ y)
    (h₂source : old₂.source = j '' orig₂.source)
    (h₂read : ∀ y ∈ orig₂.source, old₂ (j y) = orig₂ y)
    (h₁extTarget : orig₁.target = A.symm ⁻¹' interior (extChartAt I c).target)
    (h₁extSymm : (orig₁.symm : (ℝ × ℝ) → M) =
      (extChartAt I c).symm ∘ A.symm)
    (h₂extSource : orig₂.source = (extChartAt I d).source ∩
      (extChartAt I d) ⁻¹' interior (extChartAt I d).target)
    (h₂ext : (orig₂ : M → ℝ × ℝ) = A ∘ extChartAt I d)
    {z : ℝ × ℝ} (hz : z ∈ (old₁.symm.trans old₂).source) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ (old₁.symm.trans old₂) z).toLinearMap := by
  have hread := SteklovLean.TransferredChartTransition.transition_reading
    j orig₁ orig₂ old₁ old₂ h₁source h₁target h₁read hj h₂source h₂read hz
  have hzOrig : z ∈ (orig₁.symm.trans orig₂).source := by
    change z ∈ orig₁.target ∧ orig₁.symm z ∈ orig₂.source
    exact ⟨hread.1,hread.2.1⟩
  have hdet := restricted_extended_transition_det_pos I bE bW A hsource c d
    orig₁ orig₂ h₁extTarget h₁extSymm h₂extSource h₂ext (z := z) hzOrig
  have hsourceOpen : IsOpen (old₁.symm.trans old₂).source :=
    (old₁.symm.trans old₂).open_source
  have hsourceMem : (old₁.symm.trans old₂).source ∈ 𝓝 z :=
    IsOpen.mem_nhds hsourceOpen hz
  have hlocal : old₁.symm.trans old₂ =ᶠ[𝓝 z] orig₁.symm.trans orig₂ := by
    filter_upwards [hsourceMem] with w hw
    have h := SteklovLean.TransferredChartTransition.transition_reading
      j orig₁ orig₂ old₁ old₂ h₁source h₁target h₁read hj h₂source h₂read hw
    simpa only [OpenPartialHomeomorph.trans_apply] using h.2.2
  rw [hlocal.fderiv_eq]
  exact hdet

/-- The source orientation hypothesis supplies an actual pair of transferred
old-interior charts whose transition has positive determinant on its source. -/
theorem exists_oriented_transferred_interior_chart_pair
    {E H : Type*} {M C : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (A : E ≃L[ℝ] (ℝ × ℝ))
    (i : C(I.boundary M, M)) (j : C(I.boundary M, C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hboundary : ∀ b, I.IsBoundaryPoint (i b))
    (bE : Basis (Fin 2) ℝ E) (bW : Basis (Fin 2) ℝ (ℝ × ℝ))
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (c d : M) (hc : I.IsInteriorPoint c) (hd : I.IsInteriorPoint d) :
    ∃ orig₁ orig₂ : OpenPartialHomeomorph M (ℝ × ℝ),
    ∃ old₁ old₂ : OpenPartialHomeomorph
      (SteklovLean.PhysicalBoundaryCapPushout.attached i j) (ℝ × ℝ),
      old₁.source = SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j '' orig₁.source ∧
      old₁.target = orig₁.target ∧
      (orig₁.symm : (ℝ × ℝ) → M) = (extChartAt I c).symm ∘ A.symm ∧
      old₂.source = SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j '' orig₂.source ∧
      old₂.target = orig₂.target ∧
      (orig₂ : M → ℝ × ℝ) = A ∘ extChartAt I d ∧
      (∀ y ∈ orig₁.source,
        old₁ (SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j y) = orig₁ y) ∧
      (∀ y ∈ orig₂.source,
        old₂ (SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j y) = orig₂ y) ∧
      ∀ z ∈ (old₁.symm.trans old₂).source,
        0 < coordinateDeterminant bW bW
          (fderiv ℝ (old₁.symm.trans old₂) z).toLinearMap := by
  obtain ⟨orig₁,hc₁,hs₁,hsm₁,hinv₁,hsrc₁,htgt₁,hf₁,hi₁,old₁,ohs₁,oht₁,ohc₁,or₁⟩ :=
    exists_transferred_interior_chart_with_reading I A i j hi hj hboundary c hc
  obtain ⟨orig₂,hd₂,hs₂,hsm₂,hinv₂,hsrc₂,htgt₂,hf₂,hi₂,old₂,ohs₂,oht₂,ohc₂,or₂⟩ :=
    exists_transferred_interior_chart_with_reading I A i j hi hj hboundary d hd
  have hinj : Function.Injective (SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j) :=
    SteklovLean.PhysicalBoundaryCapPushout.oldInclusion_injective i j hj.injective
  have horiented : ∀ z ∈ (old₁.symm.trans old₂).source,
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (old₁.symm.trans old₂) z).toLinearMap := by
    intro z hz
    exact transferred_restricted_transition_det_pos I bE bW A hsource
      (SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i j) hinj c d orig₁ orig₂
      old₁ old₂ oht₁ ohs₁ or₁ ohs₂ or₂ htgt₁ hi₁ hsrc₂ hf₂ (z := z) hz
  refine ⟨orig₁,orig₂,old₁,old₂,ohs₁,oht₁,hi₁,ohs₂,oht₂,hf₂,or₁,or₂,?_⟩
  intro z hz
  exact horiented z hz

end SteklovLean.HuberH3OriginalChartOrientationTransfer

section AxiomCheck
/-- info: 'SteklovLean.HuberH3OriginalChartOrientationTransfer.exists_transferred_interior_chart_with_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3OriginalChartOrientationTransfer.exists_transferred_interior_chart_with_reading
/-- info: 'SteklovLean.HuberH3OriginalChartOrientationTransfer.restricted_extended_transition_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3OriginalChartOrientationTransfer.restricted_extended_transition_det_pos
/-- info: 'SteklovLean.HuberH3OriginalChartOrientationTransfer.transferred_restricted_transition_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3OriginalChartOrientationTransfer.transferred_restricted_transition_det_pos
/-- info: 'SteklovLean.HuberH3OriginalChartOrientationTransfer.exists_oriented_transferred_interior_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  SteklovLean.HuberH3OriginalChartOrientationTransfer.exists_oriented_transferred_interior_chart_pair
end AxiomCheck
