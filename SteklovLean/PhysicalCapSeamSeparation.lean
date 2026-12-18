module

public import SteklovLean.PhysicalCapSeamOpenChart
public import SteklovLean.PhysicalCapSeamFibers

@[expose] public section

/-! Distinct boundary components have disjoint actual seam images. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.PhysicalCapSeamSeparation
open PhysicalCapSeamMap PhysicalCapSeamInjectivity PhysicalBoundaryCapPushout
open FinitePhysicalBoundaryCaps SelectedBoundaryCircleRims CompactOneSidedCollar
/-- Every point in a chart target belongs to the range of its exact parametrization. -/
theorem target_subset_range {Z : Type*} [TopologicalSpace Z] {r ε : ℝ}
    (Φ : Domain r ε → Z) (e : OpenPartialHomeomorph Plane Z)
    (heD : e.source ⊆ Domain r ε)
    (he : ∀ q : Domain r ε, q.val ∈ e.source → e q.val = Φ q) :
    e.target ⊆ range Φ := by
  intro z hz
  have hs := e.mapsTo_symm hz
  refine ⟨⟨e.symm z, heD hs⟩, ?_⟩
  rw [← he _ hs]
  exact e.right_inv hz

/-- Disjoint actual parametrizations give disjoint targets for every chart
reading them, independently of how its open domain was chosen. -/
theorem disjoint_chart_targets {Z : Type*} [TopologicalSpace Z] {r ε r' ε' : ℝ}
    (Φ : Domain r ε → Z) (Ψ : Domain r' ε' → Z)
    (h : Disjoint (range Φ) (range Ψ)) (e f : OpenPartialHomeomorph Plane Z)
    (heD : e.source ⊆ Domain r ε) (hfD : f.source ⊆ Domain r' ε')
    (he : ∀ q : Domain r ε, q.val ∈ e.source → e q.val = Φ q)
    (hf : ∀ q : Domain r' ε', q.val ∈ f.source → f q.val = Ψ q) :
    Disjoint e.target f.target :=
  h.mono (target_subset_range Φ e heD he) (target_subset_range Ψ f hfD hf)

/-- Disjoint chart images have no transition domain. -/
theorem transition_source_eq_empty {Z : Type*} [TopologicalSpace Z]
    (e f : OpenPartialHomeomorph Plane Z) (h : Disjoint e.target f.target) :
    (e.trans f.symm).source = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  exact Set.disjoint_left.mp h (e.mapsTo hq.1) hq.2

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
variable [LocallyPathConnectedSpace B]
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ d, 0 < T d)
  (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)
  (i : C(B,M)) {F : B × OldTime → M} {r ε ε' : ℝ}


/-- Equality in the pushout forces equality of the original boundary components. -/
theorem seam_maps_component_eq (d d' : ConnectedComponents B)
    (hi : Function.Injective i) (hε : ε < R (index d)) (hε' : ε' < R (index d'))
    (hF : InjOn F (univ ×ˢ strip r))
    (Φ : Domain r ε → attached i (boundaryToCaps R (rimHomeomorph index T hT H R hR)))
    (ho : ∀ q : Domain r ε, ∀ ht : q.val.1 ≤ 0,
      Φ q = oldInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,⟨q.val.1,ht⟩)))
    (hc : ∀ q : Domain r ε, 0 ≤ q.val.1 →
      Φ q = capInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩)
    (Ψ : Domain r ε' → attached i (boundaryToCaps R (rimHomeomorph index T hT H R hR)))
    (ho' : ∀ q : Domain r ε', ∀ ht : q.val.1 ≤ 0,
      Ψ q = oldInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        (F ((H d' ((T d' / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d'))).val,⟨q.val.1,ht⟩)))
    (hc' : ∀ q : Domain r ε', 0 ≤ q.val.1 →
      Ψ q = capInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        ⟨index d',capPoint (R (index d')) r ε' (hR (index d')) hε' q⟩) :
    ∀ (p : Domain r ε) (q : Domain r ε'), Φ p = Ψ q → d = d' := by
  intro p q he
  by_cases hpt : p.val.1 ≤ 0
  · by_cases hqt : q.val.1 ≤ 0
    · rw [ho p hpt,ho' q hqt] at he
      have hf := oldInclusion_injective i _ (boundaryToCaps_injective R _) he
      have hh : ((H d ((T d / (2*Real.pi)*p.val.2 : ℝ) : AddCircle (T d))).val,
          (⟨p.val.1,hpt⟩ : OldTime)) =
          ((H d' ((T d' / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d'))).val,
          (⟨q.val.1,hqt⟩ : OldTime)) := by
        apply hF
        · exact ⟨mem_univ _,p.property.1.1⟩
        · exact ⟨mem_univ _,q.property.1.1⟩
        · exact hf
      have ha := congrArg (rimHomeomorph index T hT H R hR) (congrArg Prod.fst hh)
      rw [rimHomeomorph_scaled, rimHomeomorph_scaled] at ha
      exact index.injective (congrArg Sigma.fst ha)
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [ho p hpt,hc' q hqt'.le] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d') (hR _) hε' q hqt' _ he)
  · have hpt' : 0 < p.val.1 := lt_of_not_ge hpt
    by_cases hqt : q.val.1 ≤ 0
    · rw [hc p hpt'.le,ho' q hqt] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d) (hR _) hε p hpt' _ he.symm)
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [hc p hpt'.le,hc' q hqt'.le] at he
      have hh := capInclusion_injective i _ hi he
      exact index.injective (congrArg Sigma.fst hh)
end SteklovLean.PhysicalCapSeamSeparation

/-- info: 'SteklovLean.PhysicalCapSeamSeparation.seam_maps_component_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamSeparation.seam_maps_component_eq

/-- info: 'SteklovLean.PhysicalCapSeamSeparation.disjoint_chart_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamSeparation.disjoint_chart_targets
