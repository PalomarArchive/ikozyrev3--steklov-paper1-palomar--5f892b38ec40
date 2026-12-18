module

public import SteklovLean.CompactComplementEnds

@[expose] public section

/-! Compute actual ends from a cofinal compact exhaustion with nested connected open tail pieces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.PartitionSourceEnds
open CompactComplementEnds
variable {M J : Type*} [TopologicalSpace M]
  (S : Set M) (U : J → Set M)
  (hopen : ∀ j, IsOpen (U j)) (hconn : ∀ j, IsConnected (U j))
  (hdisj : Pairwise (fun j k ↦ Disjoint (U j) (U k))) (hcover : S = ⋃ j, U j)

include hcover in
theorem piece_subset (j : J) : U j ⊆ S := by rw [hcover]; exact subset_iUnion U j

include hconn hcover in
/-- Connectivity of a piece identifies its actual complementary components. -/
theorem same_component {j : J} (x y : S) (hx : x.1 ∈ U j) (hy : y.1 ∈ U j) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' U j : Set S) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range]
    have hs : U j ⊆ range (Subtype.val : S → M) := by
      intro z hz
      exact ⟨⟨z,piece_subset S U hcover j hz⟩,rfl⟩
    rw [inter_eq_left.mpr hs]
    exact (hconn j).isPreconnected
  exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent hy hx)

include hopen hdisj hcover in
/-- Distinct open pieces cannot belong to the same actual connected component. -/
theorem distinct_component {j k : J} (hjk : j ≠ k) (x y : S)
    (hx : x.1 ∈ U j) (hy : y.1 ∈ U k) :
    ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  intro heq
  let T := Subtype.val '' connectedComponent x
  have hT : IsPreconnected T := isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  let V := ⋃ k : {k : J // k ≠ j}, U k.1
  have hV : IsOpen V := isOpen_iUnion (fun k ↦ hopen k.1)
  have hd : Disjoint (U j) V := by
    apply disjoint_iUnion_right.mpr
    intro k
    exact hdisj k.2.symm
  have hsub : T ⊆ U j ∪ V := by
    rintro z ⟨q,_,rfl⟩
    have hz : q.1 ∈ ⋃ j, U j := hcover ▸ q.property
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    by_cases hk' : k = j
    · exact Or.inl (hk' ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hk'⟩,hk⟩)
  have hleft : T ⊆ U j := hT.subset_left_of_subset_union (hopen j) hV hd hsub
    ⟨x.1,⟨x,mem_connectedComponent,rfl⟩,hx⟩
  have hyx : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.mp heq.symm
  exact (Set.disjoint_left.mp (hdisj hjk)) (hleft ⟨y,hyx,rfl⟩) hy

/-- A point selected inside a connected piece, as a point of the actual tail. -/
def representative (j : J) : S :=
  ⟨(hconn j).nonempty.choose,piece_subset S U hcover j (hconn j).nonempty.choose_spec⟩

/-- Component labels are DERIVED from a connected open partition of the actual tail. -/
def componentsEquiv : J ≃ ConnectedComponents S :=
  Equiv.ofBijective (fun j ↦ ConnectedComponents.mk (representative S U hconn hcover j)) ⟨by
    intro j k heq
    by_contra hne
    exact distinct_component S U hopen hdisj hcover hne _ _
      (hconn j).nonempty.choose_spec (hconn k).nonempty.choose_spec heq,by
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    have hx : x.1 ∈ ⋃ j, U j := hcover ▸ x.property
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact ⟨j,same_component S U hconn hcover _ _ (hconn j).nonempty.choose_spec hj⟩⟩

section Exhaustion
variable (K : ℕ → Compacta M) (hK : Monotone (fun n ↦ (K n).1))
  (hcofinal : ∀ L : Compacta M, ∃ n, L.1 ⊆ (K n).1)
  (T : ℕ → J → Set M) (hTopen : ∀ n j, IsOpen (T n j))
  (hTconn : ∀ n j, IsConnected (T n j))
  (hTdisj : ∀ n, Pairwise (fun j k ↦ Disjoint (T n j) (T n k)))
  (hTcover : ∀ n, (K n).1ᶜ = ⋃ j, T n j)
  (hTmono : ∀ j, Antitone (fun n ↦ T n j))

abbrev levelEquiv (n : ℕ) : J ≃ ConnectedComponents ((K n).1ᶜ : Set M) :=
  componentsEquiv _ (T n) (hTopen n) (hTconn n) (hTdisj n) (hTcover n)

include hTmono in
theorem level_compatible {m n : ℕ} (hmn : m ≤ n) (j : J) :
    componentMap (compl_subset_compl.mpr (hK hmn))
      (levelEquiv K T hTopen hTconn hTdisj hTcover n j) =
        levelEquiv K T hTopen hTconn hTdisj hTcover m j := by
  apply same_component _ (T m) (hTconn m) (hTcover m)
  · exact hTmono j hmn (hTconn n j).nonempty.choose_spec
  · exact (hTconn m j).nonempty.choose_spec

/-- A piece index gives a coherent branch of genuine connected components. -/
def branch (j : J) : Branch K hK :=
  ⟨fun n ↦ levelEquiv K T hTopen hTconn hTdisj hTcover n j,
    fun hmn ↦ level_compatible K hK T hTopen hTconn hTdisj hTcover hTmono hmn j⟩

/-- Every branch has one constant piece index, determined already at level zero. -/
theorem branch_bijective : Function.Bijective (branch K hK T hTopen hTconn hTdisj hTcover hTmono) := by
  constructor
  · intro j k heq
    apply (levelEquiv K T hTopen hTconn hTdisj hTcover 0).injective
    exact congrArg (fun b : Branch K hK ↦ b.1 0) heq
  · intro b
    let j := (levelEquiv K T hTopen hTconn hTdisj hTcover 0).symm (b.1 0)
    refine ⟨j,?_⟩
    apply Subtype.ext
    funext n
    let k := (levelEquiv K T hTopen hTconn hTdisj hTcover n).symm (b.1 n)
    have hk : levelEquiv K T hTopen hTconn hTdisj hTcover n k = b.1 n :=
      (levelEquiv K T hTopen hTconn hTdisj hTcover n).apply_symm_apply _
    have hj : levelEquiv K T hTopen hTconn hTdisj hTcover 0 j = b.1 0 :=
      (levelEquiv K T hTopen hTconn hTdisj hTcover 0).apply_symm_apply _
    have hk0 := level_compatible K hK T hTopen hTconn hTdisj hTcover hTmono (Nat.zero_le n) k
    rw [hk,b.2 (Nat.zero_le n)] at hk0
    have he : j = k := (levelEquiv K T hTopen hTconn hTdisj hTcover 0).injective (hj.trans hk0)
    change levelEquiv K T hTopen hTconn hTdisj hTcover n j = b.1 n
    rw [he,hk]

/-- A genuine classification of ALL source ends by the connected tail pieces.
Cofinality and the actual connected open partitions are explicit geometric inputs. -/
def endsEquiv : J ≃ SourceEnd M :=
  (Equiv.ofBijective (branch K hK T hTopen hTconn hTdisj hTcover hTmono)
    (branch_bijective K hK T hTopen hTconn hTdisj hTcover hTmono)).trans
    (cofinalEquiv K hK hcofinal).symm
/-- The classification has the literal selected component at every exhaustion
level; it does not merely give an abstract cardinality equality. -/
theorem endsEquiv_component (j : J) (n : ℕ) :
    (endsEquiv K hK hcofinal T hTopen hTconn hTdisj hTcover hTmono j).component (K n) =
      levelEquiv K T hTopen hTconn hTdisj hTcover n j := by
  have h := (cofinalEquiv K hK hcofinal).apply_symm_apply
    (branch K hK T hTopen hTconn hTdisj hTcover hTmono j)
  exact congrArg (fun b : Branch K hK ↦ b.1 n) h

end Exhaustion
end SteklovLean.PartitionSourceEnds
/-- info: 'SteklovLean.PartitionSourceEnds.same_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.same_component
/-- info: 'SteklovLean.PartitionSourceEnds.distinct_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.distinct_component
/-- info: 'SteklovLean.PartitionSourceEnds.componentsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.componentsEquiv
/-- info: 'SteklovLean.PartitionSourceEnds.branch_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.branch_bijective
/-- info: 'SteklovLean.PartitionSourceEnds.endsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.endsEquiv

/-- info: 'SteklovLean.PartitionSourceEnds.endsEquiv_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartitionSourceEnds.endsEquiv_component
