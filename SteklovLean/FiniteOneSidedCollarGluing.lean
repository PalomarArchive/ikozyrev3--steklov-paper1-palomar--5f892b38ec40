module

public import SteklovLean.CompactOneSidedCollar
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.ShrinkingLemma

@[expose] public section

/-! Glue finitely many one-sided collar patches using germ equality on compact
overlaps. The patches are explicit inputs; this file supplies the gluing and
compact injectivity steps, not their geometric construction. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SteklovLean.FiniteOneSidedCollarGluing
open CompactOneSidedCollar
variable {ι B M : Type*} [Fintype ι] [Nonempty ι]
  [TopologicalSpace B] [T2Space B]

/-- Compactness on each overlap and finiteness of the family give one common
radius where every pair of patches agrees. -/
theorem exists_uniform_overlap_radius (K : ι → Set B) (hK : ∀ i, IsCompact (K i))
    (f : ι → B × OldTime → M)
    (hagree : ∀ i j x, x ∈ K i ∩ K j → f i =ᶠ[𝓝 (x,zeroTime)] f j) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, EqOn (f i) (f j) ((K i ∩ K j) ×ˢ strip r) := by
  classical
  have hh : ∀ p : ι × ι, ∃ r : ℝ, 0 < r ∧
      EqOn (f p.1) (f p.2) ((K p.1 ∩ K p.2) ×ˢ strip r) := by
    intro p
    obtain ⟨r,U,hr,hU,hKU,he⟩ := exists_uniform_eq_strip
      ((hK p.1).inter_right (hK p.2).isClosed) (hagree p.1 p.2)
    refine ⟨r,hr,?_⟩
    intro q hq
    exact he ⟨hKU hq.1,hq.2⟩
  choose r hr he using hh
  let R := Finset.univ.inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff _).mpr (fun p _ => hr p)
  refine ⟨R,hR,?_⟩
  intro i j p hp
  apply he (i,j)
  refine ⟨hp.1,?_⟩
  have hle : R ≤ r (i,j) := Finset.inf'_le _ (Finset.mem_univ (i,j))
  change -r (i,j) < (p.2 : ℝ)
  have ht : -R < (p.2 : ℝ) := hp.2
  linarith

/-- The glued map agrees with every patch on its compact support, not merely
with a patch selected at the base point. -/
theorem exists_glued_strip (K : ι → Set B) (hK : ∀ i, IsCompact (K i))
    (hcover : ∀ x : B, ∃ i, x ∈ K i)
    (f : ι → B × OldTime → M)
    (hagree : ∀ i j x, x ∈ K i ∩ K j → f i =ᶠ[𝓝 (x,zeroTime)] f j) :
    ∃ (r : ℝ) (F : B × OldTime → M), 0 < r ∧
      ∀ i, EqOn F (f i) (K i ×ˢ strip r) := by
  classical
  obtain ⟨r,hr,he⟩ := exists_uniform_overlap_radius K hK f hagree
  choose pick hpick using hcover
  let F : B × OldTime → M := fun p => f (pick p.1) p
  refine ⟨r,F,hr,?_⟩
  intro i p hp
  exact he (pick p.1) i ⟨⟨hpick p.1,hp.1⟩,hp.2⟩

/-- Agreement on a strip is agreement of germs at interior seam points. -/
theorem eventuallyEq_of_eqOn_strip {K : Set B} {r : ℝ} (hr : 0 < r)
    {F G : B × OldTime → M} (he : EqOn F G (K ×ˢ strip r))
    {x : B} (hx : x ∈ interior K) : F =ᶠ[𝓝 (x,zeroTime)] G := by
  have hs : IsOpen (strip r) := isOpen_Ioi.preimage continuous_subtype_val
  have hz : zeroTime ∈ strip r := by change -r < (0 : ℝ); linarith
  have hn : interior K ×ˢ strip r ∈ 𝓝 (x,zeroTime) :=
    (isOpen_interior.prod hs).mem_nhds ⟨hx,hz⟩
  exact Filter.mem_of_superset hn (fun p hp => he ⟨interior_subset hp.1,hp.2⟩)

/-- A finite family of locally injective patches with a common injective seam
produces a uniformly injective one-sided map. All compatibility assumptions
are local germ equalities; no uniform compatibility radius is supplied. -/
theorem exists_injective_gluing [CompactSpace B] [TopologicalSpace M] [T2Space M]
    (K : ι → Set B) (hK : ∀ i, IsCompact (K i))
    (hcover : ∀ x : B, ∃ i, x ∈ interior (K i))
    (f : ι → B × OldTime → M) (j : B → M) (hj : Function.Injective j)
    (htrace : ∀ i x, x ∈ K i → f i (x,zeroTime) = j x)
    (hagree : ∀ i k x, x ∈ K i ∩ K k → f i =ᶠ[𝓝 (x,zeroTime)] f k)
    (hcont : ∀ i x, x ∈ interior (K i) → ContinuousAt (f i) (x,zeroTime))
    (hinj : ∀ i x, x ∈ interior (K i) → ∃ W ∈ 𝓝 (x,zeroTime), InjOn (f i) W) :
    ∃ (r : ℝ) (F : B × OldTime → M), 0 < r ∧
      (∀ i, EqOn F (f i) (K i ×ˢ strip r)) ∧
      (∀ x, F (x,zeroTime) = j x) ∧
      (∀ x, ContinuousAt F (x,zeroTime)) ∧ InjOn F (univ ×ˢ strip r) := by
  obtain ⟨r,F,hr,he⟩ := exists_glued_strip K hK
    (fun x => let ⟨i,hi⟩ := hcover x; ⟨i,interior_subset hi⟩) f hagree
  have hg : ∀ i x, x ∈ interior (K i) → F =ᶠ[𝓝 (x,zeroTime)] f i :=
    fun i x hx => eventuallyEq_of_eqOn_strip hr (he i) hx
  have ht : ∀ x, F (x,zeroTime) = j x := by
    intro x
    obtain ⟨i,hi⟩ := hcover x
    exact (hg i x hi).eq_of_nhds.trans (htrace i x (interior_subset hi))
  have hc : ∀ x, ContinuousAt F (x,zeroTime) := by
    intro x
    obtain ⟨i,hi⟩ := hcover x
    exact (hcont i x hi).congr_of_eventuallyEq (hg i x hi)
  have hl : ∀ x, ∃ W ∈ 𝓝 (x,zeroTime), InjOn F W := by
    intro x
    obtain ⟨i,hi⟩ := hcover x
    obtain ⟨W,hW,hfW⟩ := hinj i x hi
    refine ⟨W ∩ {p | F p = f i p}, Filter.inter_mem hW (hg i x hi), ?_⟩
    intro p hp q hq hpq
    exact hfW hp.1 hq.1 (hp.2.symm.trans (hpq.trans hq.2))
  obtain ⟨s,U,hs,hU,hsub,hsinj⟩ := exists_uniform_injective_strip isCompact_univ
    (fun x _ y _ hxy => hj (by simpa only [ht] using hxy))
    (fun x _ => hc x) (fun x _ => hl x)
  refine ⟨min r s,F,lt_min hr hs,?_,ht,hc,?_⟩
  · intro i p hp
    apply he i
    refine ⟨hp.1,?_⟩
    have hm := min_le_left r s
    have hp' : -(min r s) < (p.2 : ℝ) := hp.2
    change -r < (p.2 : ℝ)
    linarith
  · apply hsinj.mono
    intro p hp
    refine ⟨hsub (mem_univ _),?_⟩
    have hm := min_le_right r s
    have hp' : -(min r s) < (p.2 : ℝ) := hp.2
    change -s < (p.2 : ℝ)
    linarith

/-- Compact supports with covering interiors are derived from the finite open
cover. The glued map has the germ of every original patch along its seam. -/
theorem exists_injective_gluing_of_open_cover
    [CompactSpace B] [TopologicalSpace M] [T2Space M]
    (O : ι → Set B) (hO : ∀ i, IsOpen (O i))
    (hcover : ∀ x : B, ∃ i, x ∈ O i)
    (f : ι → B × OldTime → M) (j : B → M) (hj : Function.Injective j)
    (htrace : ∀ i x, x ∈ O i → f i (x,zeroTime) = j x)
    (hagree : ∀ i k x, x ∈ O i ∩ O k → f i =ᶠ[𝓝 (x,zeroTime)] f k)
    (hcont : ∀ i x, x ∈ O i → ContinuousAt (f i) (x,zeroTime))
    (hinj : ∀ i x, x ∈ O i → ∃ W ∈ 𝓝 (x,zeroTime), InjOn (f i) W) :
    ∃ (r : ℝ) (F : B × OldTime → M), 0 < r ∧
      (∀ i x, x ∈ O i → F =ᶠ[𝓝 (x,zeroTime)] f i) ∧
      (∀ x, F (x,zeroTime) = j x) ∧
      (∀ x, ContinuousAt F (x,zeroTime)) ∧ InjOn F (univ ×ˢ strip r) := by
  classical
  obtain ⟨V,hcoverV,hV,hVO,hcompact⟩ :=
    exists_subset_iUnion_closure_subset_t2space isCompact_univ hO
      (fun x _ => Set.toFinite _) (fun x _ => mem_iUnion.mpr (hcover x))
  have hcoverK : ∀ x : B, ∃ i, x ∈ interior (closure (V i)) := by
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcoverV (mem_univ x))
    exact ⟨i,(hV i).subset_interior_iff.mpr subset_closure hi⟩
  obtain ⟨r,F,hr,he,ht,hc,hi⟩ := exists_injective_gluing
    (fun i => closure (V i)) hcompact hcoverK f j hj
    (fun i x hx => htrace i x (hVO i hx))
    (fun i k x hx => hagree i k x ⟨hVO i hx.1,hVO k hx.2⟩)
    (fun i x hx => hcont i x (hVO i (interior_subset hx)))
    (fun i x hx => hinj i x (hVO i (interior_subset hx)))
  refine ⟨r,F,hr,?_,ht,hc,hi⟩
  intro i x hx
  obtain ⟨k,hk⟩ := hcoverK x
  exact (eventuallyEq_of_eqOn_strip hr (he k) hk).trans
    (hagree k i x ⟨hVO k (interior_subset hk),hx⟩)

end SteklovLean.FiniteOneSidedCollarGluing

/-- info: 'SteklovLean.FiniteOneSidedCollarGluing.exists_uniform_overlap_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteOneSidedCollarGluing.exists_uniform_overlap_radius

/-- info: 'SteklovLean.FiniteOneSidedCollarGluing.exists_glued_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteOneSidedCollarGluing.exists_glued_strip

/-- info: 'SteklovLean.FiniteOneSidedCollarGluing.eventuallyEq_of_eqOn_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteOneSidedCollarGluing.eventuallyEq_of_eqOn_strip

/-- info: 'SteklovLean.FiniteOneSidedCollarGluing.exists_injective_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteOneSidedCollarGluing.exists_injective_gluing

/-- info: 'SteklovLean.FiniteOneSidedCollarGluing.exists_injective_gluing_of_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteOneSidedCollarGluing.exists_injective_gluing_of_open_cover
