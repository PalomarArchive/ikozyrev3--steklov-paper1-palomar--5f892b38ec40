module

public import SteklovLean.FinitePunctureCompactness
public import SteklovLean.FinitePunctureHausdorff
public import SteklovLean.FinitePunctureConnectedComponents
public import SteklovLean.PartitionSourceEnds
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A cofinal connected-tail exhaustion and actual end classification from supplied puncture charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
namespace SteklovLean.PunctureCompactExhaustion
open FinitePunctureCompactness FinitePunctureHausdorff CompactComplementEnds
variable {M J : Type*} [TopologicalSpace M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R b : J → ℝ)
  (hR : ∀ j, 0 < R j) (hb : ∀ j, 0 < b j) (hbR : ∀ j, b j < R j)
  (htarget : ∀ j, (p j).target = ball (0 : ℂ) (R j) \ {0})
  (hbase : IsCompact (truncatedCore p b))

include hbR htarget hbase in
/-- A single compact truncation gives every smaller positive truncation by
adding compact coordinate annuli. -/
theorem compact_smaller (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    IsCompact (truncatedCore p r) := by
  let A : J → Set ℂ := fun j ↦ closedBall 0 (b j) \ ball 0 (r j)
  have hA : ∀ j, IsCompact (A j) := fun j ↦ (isCompact_closedBall _ _).diff isOpen_ball
  have hAt : ∀ j, A j ⊆ (p j).target := by
    intro j z hz
    rw [htarget j]
    have hzle : ‖z‖ ≤ b j := by simpa only [A,mem_closedBall,dist_zero_right] using hz.1
    have hzge : r j ≤ ‖z‖ := le_of_not_gt (by simpa only [A,mem_ball,dist_zero_right] using hz.2)
    refine ⟨by simpa only [mem_ball,dist_zero_right] using hzle.trans_lt (hbR j),?_⟩
    intro hz0
    have : z = 0 := mem_singleton_iff.mp hz0
    simpa [this] using (hr j).trans_le hzge
  have hc := hbase.union (isCompact_iUnion (fun j ↦
    (hA j).image_of_continuousOn ((p j).continuousOn_symm.mono (hAt j))))
  apply hc.of_isClosed_subset (isClosed_truncatedCore p r)
  intro x hx
  by_cases hxb : x ∈ truncatedCore p b
  · exact Or.inl hxb
  · right
    have hex : ∃ j, x ∈ (p j).source ∧ ‖p j x‖ < b j := by
      simpa only [truncatedCore,mem_ofPred_eq,not_forall,not_imp,not_le,exists_prop] using hxb
    obtain ⟨j,hxs,hxb⟩ := hex
    apply mem_iUnion.mpr
    refine ⟨j,p j x,?_,(p j).left_inv hxs⟩
    exact ⟨by simpa only [A,mem_closedBall,dist_zero_right] using hxb.le,
      by simpa only [A,mem_ball,dist_zero_right,not_lt] using hx j hxs⟩

def radius (n : ℕ) (j : J) : ℝ := b j / ((n : ℝ) + 1)

include hb in
theorem radius_pos (n : ℕ) (j : J) : 0 < radius b n j := by
  exact div_pos (hb j) (by positivity)

include hb in
theorem radius_antitone (j : J) : Antitone (fun n ↦ radius b n j) := by
  intro m n hmn
  exact div_le_div_of_nonneg_left (hb j).le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

theorem radius_zero (j : J) : Tendsto (fun n ↦ radius b n j) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (b j)).comp (tendsto_add_atTop_nat 1)
  simpa only [radius,Function.comp_def,Nat.cast_add,Nat.cast_one] using h

/-- The actual compact original truncations, with no all-truncations assumption. -/
def compacta (n : ℕ) : Compacta M :=
  ⟨truncatedCore p (radius b n),compact_smaller p R b hbR htarget hbase _ (radius_pos b hb n)⟩

include hb in
theorem compacta_monotone : Monotone (fun n ↦ (compacta p R b hb hbR htarget hbase n).1) := by
  intro m n hmn x hx j hxs
  exact (radius_antitone b hb j hmn).trans (hx j hxs)

include hb in
theorem compacta_cofinal (hinf : PuncturesLieAtInfinity p R) (K : Compacta M) :
    ∃ n, K.1 ⊆ (compacta p R b hb hbR htarget hbase n).1 := by
  have hbound (j : J) : ∀ᶠ n in atTop, ∀ x ∈ K.1, x ∈ (p j).source →
      radius b n j ≤ ‖p j x‖ := by
    have hsep : ∀ x : M, ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, y ∈ (p j).source → δ ≤ ‖p j y‖ := by
      intro x
      obtain ⟨δ,hδ,_,U,hU,hx,hs⟩ := hinf x j
      exact ⟨δ,hδ,U,hU,hx,hs⟩
    choose δ hδ U hU hxU haway using hsep
    obtain ⟨t,hcover⟩ := K.2.elim_finite_subcover U hU (fun x _ ↦ mem_iUnion.mpr ⟨x,hxU x⟩)
    have hsmall : ∀ᶠ n in atTop, ∀ x ∈ t, radius b n j < δ x := by
      rw [Filter.eventually_all_finset]
      intro x _
      exact (radius_zero b j).eventually (Iio_mem_nhds (hδ x))
    filter_upwards [hsmall] with n hn x hx hxs
    obtain ⟨y,hy,hyU⟩ := mem_iUnion₂.mp (hcover hx)
    exact (hn y hy).le.trans (haway y x hyU hxs)
  have hall : ∀ᶠ n in atTop, ∀ j : J, ∀ x ∈ K.1, x ∈ (p j).source →
      radius b n j ≤ ‖p j x‖ := by
    rw [Filter.eventually_all]
    exact hbound
  obtain ⟨n,hn⟩ := hall.exists
  exact ⟨n,fun x hx j hxs ↦ hn j x hx hxs⟩
include hb hbR in
theorem radius_lt (n : ℕ) (j : J) : radius b n j < R j := by
  have hle := radius_antitone b hb j (Nat.zero_le n)
  have hzero : radius b 0 j = b j := by simp [radius]
  change radius b n j ≤ radius b 0 j at hle
  rw [hzero] at hle
  exact hle.trans_lt (hbR j)

def tail (n : ℕ) (j : J) : Set M :=
  (p j).source ∩ (p j) ⁻¹' ball (0 : ℂ) (radius b n j)

theorem tail_open (n : ℕ) (j : J) : IsOpen (tail p b n j) :=
  (p j).isOpen_inter_preimage isOpen_ball

include hb hbR htarget in
theorem tail_image (n : ℕ) (j : J) :
    (p j).symm '' (ball (0 : ℂ) (radius b n j) \ {0}) = tail p b n j := by
  have ht : ball (0 : ℂ) (radius b n j) \ {0} ⊆ (p j).target := by
    intro z hz
    rw [htarget j]
    exact ⟨ball_subset_ball (radius_lt R b hb hbR n j).le hz.1,hz.2⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨(p j).map_target (ht hz),?_⟩
    change p j ((p j).symm z) ∈ ball (0 : ℂ) (radius b n j)
    rw [(p j).right_inv (ht hz)]
    exact hz.1
  · intro hx
    have hpt := (p j).map_source hx.1
    rw [htarget j] at hpt
    exact ⟨p j x,⟨hx.2,hpt.2⟩,(p j).left_inv hx.1⟩

include hb hbR htarget in
theorem tail_connected (n : ℕ) (j : J) : IsConnected (tail p b n j) := by
  rw [← tail_image p R b hb hbR htarget n j]
  have ht : ball (0 : ℂ) (radius b n j) \ {0} ⊆ (p j).target := by
    intro z hz
    rw [htarget j]
    exact ⟨ball_subset_ball (radius_lt R b hb hbR n j).le hz.1,hz.2⟩
  exact (FinitePunctureConnectedComponents.isConnected_puncturedDisk _ (radius_pos b hb n j)).image
    _ ((p j).continuousOn_symm.mono ht)

include hb in
theorem tail_antitone (j : J) : Antitone (fun n ↦ tail p b n j) := by
  intro m n hmn x hx
  exact ⟨hx.1,ball_subset_ball (radius_antitone b hb j hmn) hx.2⟩

theorem tail_cover (n : ℕ) : (truncatedCore p (radius b n))ᶜ = ⋃ j, tail p b n j := by
  ext x
  simp only [truncatedCore,mem_compl_iff,mem_ofPred_eq,mem_iUnion,tail,mem_inter_iff,
    mem_preimage,mem_ball,dist_zero_right]
  push_neg
  rfl

/-- With supplied disjoint puncture charts, one compact truncation and local
properness, the chart indices classify ALL actual source ends. This does not
construct the charts from the Huber curvature hypotheses. -/
def puncturesEquivEnds (hdisj : Pairwise (fun j k ↦ Disjoint (p j).source (p k).source))
    (hinf : PuncturesLieAtInfinity p R) : J ≃ SourceEnd M :=
  PartitionSourceEnds.endsEquiv (compacta p R b hb hbR htarget hbase)
    (compacta_monotone p R b hb hbR htarget hbase)
    (compacta_cofinal p R b hb hbR htarget hbase hinf)
    (tail p b) (tail_open p b) (tail_connected p R b hb hbR htarget)
    (fun _ _ _ hjk ↦ (hdisj hjk).mono inter_subset_left inter_subset_left)
    (tail_cover p b) (tail_antitone p b hb)

/-- At every truncation of the compact exhaustion, the source-end
neighborhood classified by a puncture chart is exactly that chart's literal
small punctured-disk tail. -/
theorem puncturesEquivEnds_neighborhood_eq_tail
    (hdisj : Pairwise (fun j k ↦ Disjoint (p j).source (p k).source))
    (hinf : PuncturesLieAtInfinity p R) (n : ℕ) (j : J) :
    neighborhood (puncturesEquivEnds p R b hb hbR htarget hbase hdisj hinf j)
      (compacta p R b hb hbR htarget hbase n) = tail p b n j := by
  let K := compacta p R b hb hbR htarget hbase
  let T := tail p b
  let hK := compacta_monotone p R b hb hbR htarget hbase
  let hcofinal := compacta_cofinal p R b hb hbR htarget hbase hinf
  let hTopen := fun n ↦ tail_open p b n
  let hTconn := fun n ↦ tail_connected p R b hb hbR htarget n
  let hTdisj : ∀ n, Pairwise (fun i k ↦ Disjoint (T n i) (T n k)) :=
    fun n i k hik ↦ (hdisj hik).mono
      (by intro x hx; exact hx.1) (by intro x hx; exact hx.1)
  let hTcover := tail_cover p b
  let hTmono := tail_antitone p b hb
  let e := PartitionSourceEnds.endsEquiv K hK hcofinal T hTopen hTconn
    hTdisj hTcover hTmono
  have hselected (i : J) :
      (e i).component (K n) =
        PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n i :=
    PartitionSourceEnds.endsEquiv_component K hK hcofinal T hTopen hTconn
      hTdisj hTcover hTmono i n
  have hsame (x : M) (hxK : x ∈ (K n).1ᶜ) (i : J) (hxi : x ∈ T n i) :
      ConnectedComponents.mk ⟨x, hxK⟩ =
        PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n i := by
    let rep := PartitionSourceEnds.representative (K n).1ᶜ (T n)
      (hTconn n) (hTcover n) i
    have hrep : (rep : M) ∈ T n i := (hTconn n i).nonempty.choose_spec
    have hcomp := PartitionSourceEnds.same_component
      (K n).1ᶜ (T n) (hTconn n) (hTcover n) ⟨x, hxK⟩ rep hxi hrep
    simpa [PartitionSourceEnds.levelEquiv, PartitionSourceEnds.componentsEquiv,
      rep, PartitionSourceEnds.representative] using hcomp
  have hends : puncturesEquivEnds p R b hb hbR htarget hbase hdisj hinf = e := rfl
  rw [hends]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hxcover : (q : M) ∈ ⋃ i, T n i := by
      rw [← tail_cover p b n]
      exact q.property
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxcover
    have hfromEnd : ConnectedComponents.mk q =
        PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n j := by
      calc
        ConnectedComponents.mk q = (e j).component (K n) := hq
        _ = PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n j := hselected j
    have hfromTail := hsame q.1 q.property i hxi
    have hij : i = j := by
      apply (PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n).injective
      exact hfromTail.symm.trans hfromEnd
    simpa [hij] using hxi
  · intro hx
    have hxK : x ∈ (K n).1ᶜ := by
      change x ∈ (truncatedCore p (radius b n))ᶜ
      rw [tail_cover p b n]
      exact Set.mem_iUnion.mpr ⟨j, hx⟩
    have htoEnd := hsame x hxK j hx
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    calc
      ConnectedComponents.mk ⟨x, hxK⟩ =
          PartitionSourceEnds.levelEquiv K T hTopen hTconn hTdisj hTcover n j := htoEnd
      _ = (e j).component (K n) := (hselected j).symm

/-- Refine an independently obtained H3 source-end neighborhood together
with the exact puncture-chart tail classified by H4, provided both name the
same `SourceEnd`. -/
theorem exists_common_neighborhood_with_puncture_tail
    (η : SourceEnd M) (W : Set M)
    (hW : ∃ K : Compacta M, neighborhood η K ⊆ W)
    (hdisj : Pairwise (fun j k ↦ Disjoint (p j).source (p k).source))
    (hinf : PuncturesLieAtInfinity p R) (n : ℕ) (j : J)
    (hη : η = puncturesEquivEnds p R b hb hbR htarget hbase hdisj hinf j) :
    ∃ N : Compacta M, neighborhood η N ⊆ W ∩ tail p b n j := by
  obtain ⟨K, hK⟩ := hW
  have htail : neighborhood η (compacta p R b hb hbR htarget hbase n) ⊆ tail p b n j := by
    rw [hη]
    exact (puncturesEquivEnds_neighborhood_eq_tail p R b hb hbR htarget hbase
      hdisj hinf n j).subset
  exact CompactComplementEnds.exists_neighborhood_refining_pair η K
    (compacta p R b hb hbR htarget hbase n) hK htail

end SteklovLean.PunctureCompactExhaustion
/-- info: 'SteklovLean.PunctureCompactExhaustion.compact_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.compact_smaller
/-- info: 'SteklovLean.PunctureCompactExhaustion.radius_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.radius_antitone
/-- info: 'SteklovLean.PunctureCompactExhaustion.radius_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.radius_zero
/-- info: 'SteklovLean.PunctureCompactExhaustion.compacta_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.compacta_monotone
/-- info: 'SteklovLean.PunctureCompactExhaustion.compacta_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.compacta_cofinal

/-- info: 'SteklovLean.PunctureCompactExhaustion.tail_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.tail_connected
/-- info: 'SteklovLean.PunctureCompactExhaustion.puncturesEquivEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.puncturesEquivEnds

/-- info: 'SteklovLean.PunctureCompactExhaustion.puncturesEquivEnds_neighborhood_eq_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.puncturesEquivEnds_neighborhood_eq_tail

/-- info: 'SteklovLean.PunctureCompactExhaustion.exists_common_neighborhood_with_puncture_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCompactExhaustion.exists_common_neighborhood_with_puncture_tail
