module

public import SteklovLean.PhysicalCapSeamMap

@[expose] public section

/-! # Injectivity of the actual seam map on a short angular interval -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
namespace SteklovLean.PhysicalCapSeamInjectivity
open PhysicalCapSeamMap PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open SelectedBoundaryCircleRims PhysicalCapRimCircle FlatCapAngularQuotient
open CompactOneSidedCollar RegularEndGraph

/-- An open interval of one period has no angular identifications. -/
theorem angle_injOn (s : ℝ) :
    InjOn (fun θ : ℝ => (θ : AddCircle (2*Real.pi))) (Ioo (s-Real.pi) (s+Real.pi)) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  intro θ hθ φ hφ he
  have hθ' : θ ∈ Ico (s-Real.pi) (s-Real.pi+2*Real.pi) := ⟨hθ.1.le,by linarith [hθ.2]⟩
  have hφ' : φ ∈ Ico (s-Real.pi) (s-Real.pi+2*Real.pi) := ⟨hφ.1.le,by linarith [hφ.2]⟩
  have h := congrArg (AddCircle.equivIco (2*Real.pi) (s-Real.pi)) he
  rw [AddCircle.equivIco_coe_eq hθ',AddCircle.equivIco_coe_eq hφ'] at h
  exact congrArg Subtype.val h

theorem scaled_angle_injOn {T : ℝ} (hT : 0 < T) (s : ℝ) :
    InjOn (fun θ : ℝ => ((T/(2*Real.pi)*θ : ℝ) : AddCircle T))
      (Ioo (s-Real.pi) (s+Real.pi)) := by
  intro θ hθ φ hφ he
  have hp := congrArg (fun t => (periodRimHomeomorph T 1 hT zero_lt_one t).val) he
  rw [periodRimHomeomorph_scaled,periodRimHomeomorph_scaled] at hp
  apply angle_injOn s hθ hφ
  apply polarCircle_injective zero_lt_one
  simpa only [polarCircle_coe] using hp

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}

/-- A point at strictly positive inward cap time cannot lie on the old surface
in the actual pushout: the two pieces intersect only at radius R. -/
theorem old_ne_positive_cap (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R)
    (i : C(B,M)) (hi : Function.Injective i) {r ε : ℝ} (l : Fin L)
    (hR : 0 < R l) (hε : ε < R l) (q : Domain r ε) (hq : 0 < q.val.1) (m : M) :
    oldInclusion i (boundaryToCaps R rim) m ≠
      capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩ := by
  intro he
  obtain ⟨b,_,hb⟩ := (old_eq_cap_iff i (boundaryToCaps R rim) hi m _).mp he
  let defect : CapFamily R → ℝ := fun p => R p.1 - ‖p.2.val‖
  have hd := congrArg defect hb
  have hz : defect (boundaryToCaps R rim b) = 0 := by
    change R (rim b).1 - ‖(rim b).2.val‖ = 0
    have hh := (rim b).2.property
    rw [Metric.mem_sphere,dist_zero_right] at hh
    rw [hh,sub_self]
  rw [hz] at hd
  change 0 = R l - ‖(capPoint (R l) r ε hR hε q).val‖ at hd
  rw [capPoint_value _ _ _ _ _ q hq.le,norm_polarBase _ _
    (sub_pos.mpr (q.property.1.2.trans hε))] at hd
  linarith

/-- Positive-radius Cartesian cap coordinates are injective on the chosen
angular window, including cap time zero. -/
theorem capPoint_injective_window {R r ε : ℝ} (hR : 0 < R) (hε : ε < R)
    (s : ℝ) {p q : Domain r ε} (hp : 0 ≤ p.val.1) (hq : 0 ≤ q.val.1)
    (hpA : p.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi))
    (hqA : q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi))
    (he : capPoint R r ε hR hε p = capPoint R r ε hR hε q) : p = q := by
  have hval := congrArg Subtype.val he
  rw [capPoint_value _ _ _ _ _ p hp,capPoint_value _ _ _ _ _ q hq] at hval
  have hpn : 0 < R-p.val.1 := sub_pos.mpr (p.property.1.2.trans hε)
  have hqn : 0 < R-q.val.1 := sub_pos.mpr (q.property.1.2.trans hε)
  have hn := congrArg norm hval
  rw [norm_polarBase _ _ hpn,norm_polarBase _ _ hqn] at hn
  have ht : p.val.1 = q.val.1 := by linarith
  have ha : p.val.2 = q.val.2 := by
    apply angle_injOn s hpA hqA
    apply polarCircle_injective hpn
    simp only [polarCircle_coe]
    rw [← ht] at hval
    exact hval
  exact Subtype.ext (Prod.ext ht ha)

variable [LocallyPathConnectedSpace B]
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ d, 0 < T d)
  (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)
  (i : C(B,M)) {F : B × OldTime → M} {r ε : ℝ}

/-- Every seam map with the proved actual branch formulas is injective on
an angular window of length 2*pi. The proof uses the genuine pushout's exact
intersection, not an assumed injectivity of the glued map. -/
theorem seam_map_injOn (d : ConnectedComponents B) (s : ℝ)
    (hi : Function.Injective i) (hε : ε < R (index d))
    (hF : InjOn F (univ ×ˢ strip r))
    (Φ : Domain r ε → attached i (boundaryToCaps R (rimHomeomorph index T hT H R hR)))
    (ho : ∀ q : Domain r ε, ∀ ht : q.val.1 ≤ 0,
      Φ q = oldInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,⟨q.val.1,ht⟩)))
    (hc : ∀ q : Domain r ε, 0 ≤ q.val.1 →
      Φ q = capInclusion i (boundaryToCaps R (rimHomeomorph index T hT H R hR))
        ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩) :
    InjOn Φ {q | q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi)} := by
  intro p hp q hq he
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
      exact Subtype.ext (Prod.ext ht (scaled_angle_injOn (hT d) s hp hq ha))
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
      exact capPoint_injective_window (hR _) hε s hpt'.le hqt'.le hp hq (Subtype.ext hv)
end SteklovLean.PhysicalCapSeamInjectivity

/-- info: 'SteklovLean.PhysicalCapSeamInjectivity.old_ne_positive_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamInjectivity.old_ne_positive_cap

/-- info: 'SteklovLean.PhysicalCapSeamInjectivity.seam_map_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamInjectivity.seam_map_injOn
