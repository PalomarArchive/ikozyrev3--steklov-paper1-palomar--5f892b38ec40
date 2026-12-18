module

public import SteklovLean.PhysicalCapCartesianTransition

@[expose] public section

/-! Exact original-surface reading of the actual old-interior/seam overlap. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.PhysicalCapOldOverlap
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → q.val.1 ≤ 0 →
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
  (h : OpenPartialHomeomorph M Plane) (hinterior : h.source ⊆ (range i)ᶜ)
  (k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane)
  (hks : k.source = oldInclusion i (boundaryToCaps R rim) '' h.source)
  (hkr : ∀ x ∈ h.source, k (oldInclusion i (boundaryToCaps R rim) x) = h x)
include hi hR hε heD C ho hc hinterior hks hkr

/-- The overlap is strictly on the old side; its original point belongs to the
original chart domain, and the coordinate transition has its literal reading. -/
theorem overlap_reading {p : Plane} (hp : p ∈ (e.trans k).source) :
    p.1 < 0 ∧ C p ∈ h.source ∧ (e.trans k) p = h (C p) := by
  have hpe : p ∈ e.source := hp.1
  have hpk : e p ∈ k.source := hp.2
  rw [hks] at hpk
  obtain ⟨x,hx,hxe⟩ := hpk
  let q : Domain r ε := ⟨p,heD hpe⟩
  have hneg : p.1 < 0 := by
    by_contra hn
    have ht : 0 ≤ q.val.1 := le_of_not_gt hn
    have hh := hxe.trans (hc q hpe ht)
    obtain ⟨b,hb,_⟩ := (old_eq_cap_iff i (boundaryToCaps R rim) hi _ _).mp hh
    exact hinterior hx ⟨b,hb⟩
  have hxp : x = C p := oldInclusion_injective i _ (boundaryToCaps_injective R rim)
    (hxe.trans (ho q hpe hneg.le))
  have hCp : C p ∈ h.source := hxp ▸ hx
  refine ⟨hneg,hCp,?_⟩
  change k (e p) = h (C p)
  rw [ho q hpe hneg.le]
  exact hkr _ hCp

/-- The actual reverse transition is the original collar inverse composed
with the inverse of the original interior chart. -/
theorem inverse_reading (J : M → Plane)
    (hJ : ∀ p ∈ e.source, p.1 ≤ 0 → J (C p) = p)
    {x : Plane} (hx : x ∈ (e.trans k).target) :
    (e.trans k).symm x = J (h.symm x) ∧
    h.symm x ∈ C '' (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) ∧ x ∈ h.target := by
  let p := (e.trans k).symm x
  have hp : p ∈ (e.trans k).source := (e.trans k).mapsTo_symm hx
  obtain ⟨hneg,hCp,heq⟩ := overlap_reading R rim i hi l hR hε e heD C ho hc h hinterior k hks hkr hp
  have hpx : h (C p) = x := heq.symm.trans ((e.trans k).right_inv hx)
  have hinv : h.symm x = C p := by rw [← hpx,h.left_inv hCp]
  refine ⟨?_,?_,?_⟩
  · rw [hinv,hJ p hp.1 hneg.le]
  · rw [hinv]
    exact ⟨p,⟨hp.1,⟨hneg.le,mem_univ _⟩⟩,rfl⟩
  · exact hpx ▸ h.mapsTo hCp
/-- The fitted original collar and its inverse prove both actual transitions
smooth, for every smooth interior chart of the original manifold. -/
theorem smooth_transitions {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (J : M → Plane)
    (hC : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))))
    (hJ : ContMDiffOn I 𝓘(ℝ,Plane) ∞ J (C '' (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ)))))
    (hleft : ∀ p ∈ e.source, p.1 ≤ 0 → J (C p) = p)
    (hh : ContMDiffOn I 𝓘(ℝ,Plane) ∞ h h.source)
    (hhInv : ContMDiffOn 𝓘(ℝ,Plane) I ∞ h.symm h.target) :
    ContDiffOn ℝ ∞ (e.trans k) (e.trans k).source ∧
    ContDiffOn ℝ ∞ (e.trans k).symm (e.trans k).target := by
  have hread := fun p hp => overlap_reading R rim i hi l hR hε e heD C ho hc h hinterior k hks hkr (p := p) hp
  have hback := fun x hx => inverse_reading R rim i hi l hR hε e heD C ho hc h hinterior k hks hkr J hleft (x := x) hx
  constructor
  · have hs : (e.trans k).source ⊆ e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ)) := by
      intro p hp
      exact ⟨hp.1,⟨(hread p hp).1.le,mem_univ _⟩⟩
    have hm : MapsTo C (e.trans k).source h.source := fun p hp => (hread p hp).2.1
    exact (hh.comp (hC.mono hs) hm).contDiffOn.congr (fun p hp => (hread p hp).2.2)
  · have ht : (e.trans k).target ⊆ h.target := fun x hx => (hback x hx).2.2
    have hm : MapsTo h.symm (e.trans k).target
        (C '' (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ)))) := fun x hx => (hback x hx).2.1
    exact (hJ.comp (hhInv.mono ht) hm).contDiffOn.congr (fun x hx => (hback x hx).1)

end SteklovLean.PhysicalCapOldOverlap

/-- info: 'SteklovLean.PhysicalCapOldOverlap.inverse_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapOldOverlap.inverse_reading

/-- info: 'SteklovLean.PhysicalCapOldOverlap.smooth_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapOldOverlap.smooth_transitions
