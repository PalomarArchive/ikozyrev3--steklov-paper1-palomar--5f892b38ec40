module

public import SteklovLean.EndComponentCompactCover

@[expose] public section

/-! # Ends through all compact source complements

An end is a coherent choice of actual connected components outside every
compact source set. A cofinal compact exhaustion gives exactly these ends.
-/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set
namespace SteklovLean.CompactComplementEnds
variable {M : Type*} [TopologicalSpace M]

/-- Canonical component map induced by inclusion of source subsets. -/
def componentMap {U V : Set M} (h : V ⊆ U) : ConnectedComponents V → ConnectedComponents U :=
  (show Continuous (fun q : V ↦ (⟨q.1, h q.2⟩ : U)) from
    continuous_subtype_val.subtype_mk _).connectedComponentsMap

theorem componentMap_refl (U : Set M) (c : ConnectedComponents U) :
    componentMap (Subset.refl U) c = c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

theorem componentMap_trans {U V W : Set M} (hVU : V ⊆ U) (hWV : W ⊆ V)
    (c : ConnectedComponents W) :
    componentMap hVU (componentMap hWV c) = componentMap (hWV.trans hVU) c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- Exact set equalities transport the finite-image property of the actual
component map; all inclusion proofs are immaterial. -/
theorem finite_componentMap_range_congr {U V U' V' : Set M}
    (h : V ⊆ U) (h' : V' ⊆ U') (hU : U = U') (hV : V = V') :
    (range (componentMap h)).Finite ↔ (range (componentMap h')).Finite := by
  subst U'
  subst V'
  rfl

/-- Compact subsets of the original source, with no chosen exhaustion. -/
abbrev Compacta (M : Type*) [TopologicalSpace M] := {K : Set M // IsCompact K}

/-- The inverse limit over ALL compact source complements. -/
@[ext] structure SourceEnd (M : Type*) [TopologicalSpace M] where
  component : ∀ K : Compacta M, ConnectedComponents (K.1ᶜ : Set M)
  coherent : ∀ {K L : Compacta M} (hKL : K.1 ⊆ L.1),
    componentMap (compl_subset_compl.mpr hKL) (component L) = component K

/-- A coherent branch on one compact exhaustion. -/
def Branch (K : ℕ → Compacta M) (hK : Monotone (fun n ↦ (K n).1)) :=
  {u : ∀ n, ConnectedComponents ((K n).1ᶜ : Set M) //
    ∀ {i j : ℕ} (hij : i ≤ j),
      componentMap (compl_subset_compl.mpr (hK hij)) (u j) = u i}

/-- Restriction of a source end to the chosen compact exhaustion. -/
def restrict (K : ℕ → Compacta M) (hK : Monotone (fun n ↦ (K n).1))
    (e : SourceEnd M) : Branch K hK :=
  ⟨fun n ↦ e.component (K n), fun hij ↦ e.coherent (hK hij)⟩

/-- Cofinality makes the restriction injective. -/
theorem restrict_injective (K : ℕ → Compacta M)
    (hK : Monotone (fun n ↦ (K n).1))
    (hcofinal : ∀ L : Compacta M, ∃ n, L.1 ⊆ (K n).1) :
    Function.Injective (restrict K hK) := by
  intro e f hef
  apply SourceEnd.ext
  funext L
  obtain ⟨n, hn⟩ := hcofinal L
  have hsame : e.component (K n) = f.component (K n) :=
    congrArg (fun b : Branch K hK ↦ b.1 n) hef
  rw [← e.coherent hn, ← f.coherent hn, hsame]

/-- Every coherent branch extends uniquely to all compact complements.
The proof compares arbitrary dominating indices at their maximum. -/
theorem exists_unique_extension (K : ℕ → Compacta M)
    (hK : Monotone (fun n ↦ (K n).1))
    (hcofinal : ∀ L : Compacta M, ∃ n, L.1 ⊆ (K n).1)
    (u : Branch K hK) :
    ∃! e : SourceEnd M, restrict K hK e = u := by
  classical
  have hcf := hcofinal
  choose N hN using hcf
  let c : ∀ L : Compacta M, ConnectedComponents (L.1ᶜ : Set M) := fun L ↦
    componentMap (compl_subset_compl.mpr (hN L)) (u.1 (N L))
  have hc : ∀ (L : Compacta M) n (hn : L.1 ⊆ (K n).1),
      componentMap (compl_subset_compl.mpr hn) (u.1 n) = c L := by
    intro L n hn
    let m := max n (N L)
    have hnm : n ≤ m := le_max_left _ _
    have hNm : N L ≤ m := le_max_right _ _
    rw [← u.2 hnm, componentMap_trans]
    change _ = componentMap (compl_subset_compl.mpr (hN L)) (u.1 (N L))
    rw [← u.2 hNm, componentMap_trans]
  let e : SourceEnd M :=
    { component := c
      coherent := by
        intro L T hLT
        change componentMap (compl_subset_compl.mpr hLT)
          (componentMap (compl_subset_compl.mpr (hN T)) (u.1 (N T))) = c L
        rw [componentMap_trans]
        exact hc L (N T) (hLT.trans (hN T)) }
  have he : restrict K hK e = u := by
    apply Subtype.ext
    funext n
    change c (K n) = u.1 n
    rw [← hc (K n) n (Subset.refl _), componentMap_refl]
  exact ⟨e, he, fun f hf ↦ restrict_injective K hK hcofinal (hf.trans he.symm)⟩

/-- A cofinal exhaustion computes precisely the same set of source ends. -/
def cofinalEquiv (K : ℕ → Compacta M) (hK : Monotone (fun n ↦ (K n).1))
    (hcofinal : ∀ L : Compacta M, ∃ n, L.1 ⊆ (K n).1) : SourceEnd M ≃ Branch K hK :=
  Equiv.ofBijective (restrict K hK)
    ⟨restrict_injective K hK hcofinal,
      fun u ↦ let ⟨e, he, _⟩ := exists_unique_extension K hK hcofinal u; ⟨e, he⟩⟩

/-- The actual source component neighborhood selected by an end outside K. -/
def neighborhood (e : SourceEnd M) (K : Compacta M) : Set M :=
  Subtype.val '' {q : (K.1ᶜ : Set M) | ConnectedComponents.mk q = e.component K}

/-- Enlarging the compact core shrinks the selected end neighborhood. -/
theorem neighborhood_mono (e : SourceEnd M) {K L : Compacta M} (hKL : K.1 ⊆ L.1) :
    neighborhood e L ⊆ neighborhood e K := by
  rintro x ⟨q, hq, rfl⟩
  refine ⟨⟨q.1, compl_subset_compl.mpr hKL q.2⟩, ?_, rfl⟩
  have h := e.coherent hKL
  rw [← hq] at h
  exact h

/-- Any two neighborhoods selected by the same source end have a common
refinement of the same form: enlarge the compact core to the union.  This
lets independently constructed charts be compared on one literal physical
end neighborhood. -/
theorem exists_neighborhood_refining_pair (e : SourceEnd M)
    (K L : Compacta M) {U V : Set M}
    (hU : neighborhood e K ⊆ U) (hV : neighborhood e L ⊆ V) :
    ∃ N : Compacta M, neighborhood e N ⊆ U ∩ V := by
  refine ⟨⟨K.1 ∪ L.1, K.2.union L.2⟩, ?_⟩
  intro x hx
  refine ⟨hU (neighborhood_mono e (by intro y hy; exact Or.inl hy) hx), ?_⟩
  exact hV (neighborhood_mono e (by intro y hy; exact Or.inr hy) hx)

/-- Distinct ends are distinguished outside some compact source subset. -/
theorem exists_distinguishing_compact {e f : SourceEnd M} (hne : e ≠ f) :
    ∃ K : Compacta M, e.component K ≠ f.component K := by
  classical
  by_contra h
  apply hne
  apply SourceEnd.ext
  funext K
  by_contra hn
  exact h ⟨K, hn⟩

/-- A finite family of distinct ends has pairwise disjoint component
neighborhoods outside ONE compact source set. This does not yet select
or truncate any graph chart. -/
theorem exists_common_compact_disjoint_neighborhoods {J : Type*} [Finite J]
    (e : J → SourceEnd M) (he : Function.Injective e) :
    ∃ K : Compacta M, ∀ {i j : J}, i ≠ j → Disjoint (neighborhood (e i) K) (neighborhood (e j) K) := by
  classical
  letI := Fintype.ofFinite J
  have hp : ∀ p : J × J, ∃ L : Compacta M,
      p.1 ≠ p.2 → (e p.1).component L ≠ (e p.2).component L := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨⟨∅, isCompact_empty⟩, fun hn ↦ (hn h).elim⟩
    · obtain ⟨L, hL⟩ := exists_distinguishing_compact (fun hEq ↦ h (he hEq))
      exact ⟨L, fun _ ↦ hL⟩
  choose L hL using hp
  let K : Compacta M := ⟨⋃ p : J × J, (L p).1, isCompact_iUnion (fun p ↦ (L p).2)⟩
  refine ⟨K, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have hqp' : q = p := Subtype.ext hqp
  subst q
  have hsub : (L (i, j)).1 ⊆ K.1 := subset_iUnion_of_subset (i, j) subset_rfl
  have hEq : (e i).component K = (e j).component K := hp.symm.trans hq
  have hsmall := congrArg (componentMap (compl_subset_compl.mpr hsub)) hEq
  rw [(e i).coherent hsub, (e j).coherent hsub] at hsmall
  exact hL (i, j) hij hsmall

end SteklovLean.CompactComplementEnds

/-- info: 'SteklovLean.CompactComplementEnds.componentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.componentMap

/-- info: 'SteklovLean.CompactComplementEnds.componentMap_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.componentMap_refl

/-- info: 'SteklovLean.CompactComplementEnds.componentMap_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.componentMap_trans

/-- info: 'SteklovLean.CompactComplementEnds.finite_componentMap_range_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.finite_componentMap_range_congr

/-- info: 'SteklovLean.CompactComplementEnds.Compacta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.Compacta

/-- info: 'SteklovLean.CompactComplementEnds.SourceEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.SourceEnd

/-- info: 'SteklovLean.CompactComplementEnds.Branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.Branch

/-- info: 'SteklovLean.CompactComplementEnds.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.restrict

/-- info: 'SteklovLean.CompactComplementEnds.restrict_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.restrict_injective

/-- info: 'SteklovLean.CompactComplementEnds.exists_unique_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.exists_unique_extension

/-- info: 'SteklovLean.CompactComplementEnds.cofinalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.cofinalEquiv

/-- info: 'SteklovLean.CompactComplementEnds.neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.neighborhood

/-- info: 'SteklovLean.CompactComplementEnds.neighborhood_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.neighborhood_mono

/-- info: 'SteklovLean.CompactComplementEnds.exists_neighborhood_refining_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.exists_neighborhood_refining_pair

/-- info: 'SteklovLean.CompactComplementEnds.exists_distinguishing_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.exists_distinguishing_compact

/-- info: 'SteklovLean.CompactComplementEnds.exists_common_compact_disjoint_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactComplementEnds.exists_common_compact_disjoint_neighborhoods
