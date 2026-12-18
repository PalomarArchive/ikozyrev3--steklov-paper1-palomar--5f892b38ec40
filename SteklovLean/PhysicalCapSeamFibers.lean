module

public import SteklovLean.PhysicalCapSeamInjectivity

@[expose] public section

/-! Exact fibers of the source seam map, including overlaps across angle periods. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.PhysicalCapSeamFibers
open PhysicalCapSeamMap PhysicalCapSeamInjectivity PhysicalBoundaryCapPushout
open FinitePhysicalBoundaryCaps SelectedBoundaryCircleRims PhysicalCapRimCircle
open FlatCapAngularQuotient CompactOneSidedCollar RegularEndGraph

theorem scaled_angle_eq {T θ φ : ℝ} (hT : 0 < T)
    (he : ((T/(2*Real.pi)*θ : ℝ) : AddCircle T) = (T/(2*Real.pi)*φ : ℝ)) :
    (θ : AddCircle (2*Real.pi)) = φ := by
  have hp := congrArg (fun t => (periodRimHomeomorph T 1 hT zero_lt_one t).val) he
  rw [periodRimHomeomorph_scaled,periodRimHomeomorph_scaled] at hp
  apply polarCircle_injective zero_lt_one
  simpa only [polarCircle_coe] using hp

theorem capPoint_fiber {R r ε : ℝ} (hR : 0 < R) (hε : ε < R)
    {p q : Domain r ε} (hp : 0 ≤ p.val.1) (hq : 0 ≤ q.val.1)
    (he : capPoint R r ε hR hε p = capPoint R r ε hR hε q) :
    p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2 := by
  have hv := congrArg Subtype.val he
  rw [capPoint_value _ _ _ _ _ p hp,capPoint_value _ _ _ _ _ q hq] at hv
  have hpn : 0 < R-p.val.1 := sub_pos.mpr (p.property.1.2.trans hε)
  have hqn : 0 < R-q.val.1 := sub_pos.mpr (q.property.1.2.trans hε)
  have hn := congrArg norm hv
  rw [norm_polarBase _ _ hpn,norm_polarBase _ _ hqn] at hn
  have ht : p.val.1 = q.val.1 := by linarith
  refine ⟨ht, ?_⟩
  apply polarCircle_injective hpn
  simp only [polarCircle_coe]
  rwa [← ht] at hv

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
variable [LocallyPathConnectedSpace B]
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ d, 0 < T d)
  (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)
  (i : C(B,M)) {F : B × OldTime → M} {r ε : ℝ}

include hT in
/-- Equal points in the actual glued space have the same time and angle modulo 2*pi. -/
theorem seam_map_fiber_of_rim (rim : B ≃ₜ RimFamily R) (d : ConnectedComponents B)
    (hi : Function.Injective i) (hε : ε < R (index d))
    (hF : InjOn F (univ ×ˢ strip r))
    (Φ : Domain r ε → attached i (boundaryToCaps R rim))
    (ho : ∀ q : Domain r ε, ∀ ht : q.val.1 ≤ 0,
      Φ q = oldInclusion i (boundaryToCaps R rim)
        (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,⟨q.val.1,ht⟩)))
    (hc : ∀ q : Domain r ε, 0 ≤ q.val.1 →
      Φ q = capInclusion i (boundaryToCaps R rim)
        ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩) :
    ∀ p q : Domain r ε, Φ p = Φ q →
      p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2 := by
  intro p q he
  by_cases hpt : p.val.1 ≤ 0
  · by_cases hqt : q.val.1 ≤ 0
    · rw [ho p hpt,ho q hqt] at he
      have hf := oldInclusion_injective i _ (boundaryToCaps_injective R _) he
      have hh : ((H d ((T d / (2*Real.pi)*p.val.2 : ℝ) : AddCircle (T d))).val,
          (⟨p.val.1,hpt⟩ : OldTime)) =
          ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,
          (⟨q.val.1,hqt⟩ : OldTime)) := by
        apply hF
        · exact ⟨mem_univ _,p.property.1.1⟩
        · exact ⟨mem_univ _,q.property.1.1⟩
        · exact hf
      have ht := congrArg (fun z : B × OldTime => z.2.val) hh
      have ha := (H d).injective (Subtype.ext (congrArg Prod.fst hh))
      exact ⟨ht, scaled_angle_eq (hT d) ha⟩
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [ho p hpt,hc q hqt'.le] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d) (hR _) hε q hqt' _ he)
  · have hpt' : 0 < p.val.1 := lt_of_not_ge hpt
    by_cases hqt : q.val.1 ≤ 0
    · rw [hc p hpt'.le,ho q hqt] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d) (hR _) hε p hpt' _ he.symm)
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [hc p hpt'.le,hc q hqt'.le] at he
      have hh := capInclusion_injective i _ hi he
      have hv := congrArg (fun z : CapFamily R => z.2.val) hh
      exact capPoint_fiber (hR _) hε hpt'.le hqt'.le (Subtype.ext hv)

/-- Equal points in the actual glued space have the same time and angle modulo 2*pi. -/
theorem seam_map_fiber (d : ConnectedComponents B)
    (hi : Function.Injective i) (hε : ε < R (index d))
    (hF : InjOn F (univ ×ˢ strip r))
    (Φ : Domain r ε → attached i (boundaryToCaps R (rimHomeomorph index T hT H R hR)))
    (ho : ∀ q : Domain r ε, ∀ ht : q.val.1 ≤ 0,
      Φ q = oldInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,⟨q.val.1,ht⟩)))
    (hc : ∀ q : Domain r ε, 0 ≤ q.val.1 →
      Φ q = capInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩) :
    ∀ p q : Domain r ε, Φ p = Φ q →
      p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2 := by
  intro p q he
  by_cases hpt : p.val.1 ≤ 0
  · by_cases hqt : q.val.1 ≤ 0
    · rw [ho p hpt,ho q hqt] at he
      have hf := oldInclusion_injective i _ (boundaryToCaps_injective R _) he
      have hh : ((H d ((T d / (2*Real.pi)*p.val.2 : ℝ) : AddCircle (T d))).val,
          (⟨p.val.1,hpt⟩ : OldTime)) =
          ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,
          (⟨q.val.1,hqt⟩ : OldTime)) := by
        apply hF
        · exact ⟨mem_univ _,p.property.1.1⟩
        · exact ⟨mem_univ _,q.property.1.1⟩
        · exact hf
      have ht := congrArg (fun z : B × OldTime => z.2.val) hh
      have ha := (H d).injective (Subtype.ext (congrArg Prod.fst hh))
      exact ⟨ht, scaled_angle_eq (hT d) ha⟩
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [ho p hpt,hc q hqt'.le] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d) (hR _) hε q hqt' _ he)
  · have hpt' : 0 < p.val.1 := lt_of_not_ge hpt
    by_cases hqt : q.val.1 ≤ 0
    · rw [hc p hpt'.le,ho q hqt] at he
      exact False.elim (old_ne_positive_cap R _ i hi (index d) (hR _) hε p hpt' _ he.symm)
    · have hqt' : 0 < q.val.1 := lt_of_not_ge hqt
      rw [hc p hpt'.le,hc q hqt'.le] at he
      have hh := capInclusion_injective i _ hi he
      have hv := congrArg (fun z : CapFamily R => z.2.val) hh
      exact capPoint_fiber (hR _) hε hpt'.le hqt'.le (Subtype.ext hv)
end SteklovLean.PhysicalCapSeamFibers

/-- info: 'SteklovLean.PhysicalCapSeamFibers.seam_map_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamFibers.seam_map_fiber

/-- info: 'SteklovLean.PhysicalCapSeamFibers.seam_map_fiber_of_rim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamFibers.seam_map_fiber_of_rim
