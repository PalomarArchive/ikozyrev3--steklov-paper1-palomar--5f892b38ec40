module

public import SteklovLean.SelectedBoundaryCircleRims
public import SteklovLean.CompactOneSidedCollar
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-! # A continuous two-sided seam map into the actual finite cap pushout -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace SteklovLean.PhysicalCapSeamMap
open CompactOneSidedCollar PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open SelectedBoundaryCircleRims RegularEndGraph
abbrev Plane := ℝ × ℝ
abbrev Domain (r ε : ℝ) := Ioo (-r) ε ×ˢ (univ : Set ℝ)

/-- Extend the cap side constantly across negative times only to define a
continuous branch; the assembled map uses it at nonnegative times. -/
def capPoint (R r ε : ℝ) (hR : 0 < R) (hε : ε < R) (q : Domain r ε) : ClosedCap R :=
  ⟨polarBase (R - max q.val.1 0) q.val.2, by
    have hm : max q.val.1 0 < R := max_lt (q.property.1.2.trans hε) hR
    rw [Metric.mem_closedBall,dist_zero_right,norm_polarBase _ _ (sub_pos.mpr hm)]
    linarith [le_max_right q.val.1 (0 : ℝ)]⟩

/-- On its used side this is the unmodified Cartesian Fermi polar map. -/
theorem capPoint_value (R r ε : ℝ) (hR : 0 < R) (hε : ε < R)
    (q : Domain r ε) (ht : 0 ≤ q.val.1) :
    (capPoint R r ε hR hε q).val = polarBase (R-q.val.1) q.val.2 := by
  simp only [capPoint,max_eq_left ht]

theorem continuous_capPoint (R r ε : ℝ) (hR : 0 < R) (hε : ε < R) :
    Continuous (capPoint R r ε hR hε) := by
  apply Continuous.subtype_mk
  exact continuous_uncurried_polarBase.comp
    ((continuous_const.sub ((continuous_fst.comp continuous_subtype_val).max continuous_const)).prodMk
      (continuous_snd.comp continuous_subtype_val))

variable {B M : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B]
  [TopologicalSpace M] {L : ℕ}
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ d, 0 < T d)
  (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)
  (i : C(B,M)) {F : B × OldTime → M} {r ε : ℝ}

/-- The exact finite rim formula and original trace identity produce a genuine
continuous map across both sides of the seam, into the actual pushout. -/
theorem exists_seam_map (d : ConnectedComponents B) (hr : 0 < r)
    (hε : ε < R (index d))
    (hF : ContinuousOn F (univ ×ˢ strip r))
    (htrace : ∀ b, F (b,zeroTime) = i b) :
    let rim := rimHomeomorph index T hT H R hR
    let j := boundaryToCaps R rim
    ∃ Φ : C(Domain r ε, attached i j),
      (∀ q : Domain r ε, ∀ ht : q.val.1 ≤ 0,
        Φ q = oldInclusion i j
          (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,
            ⟨q.val.1,ht⟩))) ∧
      (∀ q : Domain r ε, 0 ≤ q.val.1 →
        Φ q = capInclusion i j
          ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩) := by
  classical
  let rim := rimHomeomorph index T hT H R hR
  let j := boundaryToCaps R rim
  let γ : ℝ → B := fun θ => (H d ((T d / (2*Real.pi)*θ : ℝ) : AddCircle (T d))).val
  have hγ : Continuous γ := continuous_subtype_val.comp
    ((H d).continuous.comp ((AddCircle.continuous_mk' (T d)).comp
      (continuous_const.mul continuous_id)))
  let lift : Domain r ε → B × OldTime := fun q =>
    (γ q.val.2,⟨min q.val.1 0,by change min q.val.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
  have hL : Continuous lift :=
    (hγ.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (((continuous_fst.comp continuous_subtype_val).min continuous_const).subtype_mk _)
  have hm : MapsTo lift univ (univ ×ˢ strip r) := by
    intro q _
    exact ⟨mem_univ _,lt_min q.property.1.1 (by linarith)⟩
  let old : Domain r ε → attached i j := fun q => oldInclusion i j (F (lift q))
  let cap : Domain r ε → attached i j := fun q =>
    capInclusion i j ⟨index d,capPoint (R (index d)) r ε (hR (index d)) hε q⟩
  have ho : Continuous old := (oldInclusion i j).continuous.comp
    (hF.comp_continuous hL (fun q => hm (mem_univ q)))
  have hp : Continuous cap := (capInclusion i j).continuous.comp
    (continuous_sigmaMk.comp (continuous_capPoint _ _ _ _ _))
  have hseam (q : Domain r ε) (hq : q.val.1 = 0) : old q = cap q := by
    have ht : lift q = (γ q.val.2,zeroTime) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [lift,zeroTime,hq]
    change oldInclusion i j (F (lift q)) = _
    rw [ht,htrace,boundary_identified]
    change capInclusion i j (rimFamilyToCaps R (rim (γ q.val.2))) = _
    rw [SelectedBoundaryCircleRims.rimHomeomorph_scaled]
    apply congrArg (capInclusion i j)
    apply congrArg (Sigma.mk (index d))
    apply Subtype.ext
    simp [rimToCap,capPoint,hq]
  let Φ : C(Domain r ε,attached i j) :=
    ⟨fun q => if q.val.1 ≤ 0 then old q else cap q,
      ho.if_le hp (continuous_fst.comp continuous_subtype_val) continuous_const hseam⟩
  refine ⟨Φ,?_,?_⟩
  · intro q ht
    change (if q.val.1 ≤ 0 then old q else cap q) = _
    rw [if_pos ht]
    change oldInclusion i j (F (γ q.val.2,⟨min q.val.1 0,_⟩)) = _
    simp only [min_eq_left ht]
    rfl
  · intro q ht
    change (if q.val.1 ≤ 0 then old q else cap q) = cap q
    by_cases hq : q.val.1 ≤ 0
    · rw [if_pos hq]
      exact hseam q (le_antisymm hq ht)
    · rw [if_neg hq]
end SteklovLean.PhysicalCapSeamMap

/-- info: 'SteklovLean.PhysicalCapSeamMap.exists_seam_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamMap.exists_seam_map
