module

public import SteklovLean.FiniteEndTreeCompactness
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # Extracting a compact core from every regular inverse-limit end

The inverse system consists of the actual connected components of nested
source tails. Finite components and branchwise containment in a selected end
are explicit; the single global compact cover is a derived conclusion.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.EndComponentCompactCover

variable {M J : Type*} [TopologicalSpace M]
  (U : ℕ → Set M) (hU : Antitone U)

/-- Canonical projection of actual source components along a tail inclusion. -/
def projection {i j : ℕ} (hij : i ≤ j) :
    ConnectedComponents (U j) → ConnectedComponents (U i) :=
  (show Continuous (fun q : U j ↦ (⟨q.1, hU hij q.2⟩ : U i)) from
    continuous_subtype_val.subtype_mk _).connectedComponentsMap

theorem projection_refl (i : ℕ) (c : ConnectedComponents (U i)) :
    projection U hU (le_refl i) c = c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

theorem projection_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (c : ConnectedComponents (U k)) :
    projection U hU hij (projection U hU hjk c) = projection U hU (hij.trans hjk) c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

/-- Every inverse-limit end has one neighborhood in a selected source end.
Finite-component compactness produces one global source core. Surjectivity
of the component projections and a pre-existing core cover are unnecessary. -/
theorem exists_compact_cover_of_regular_branches
    [∀ n, Finite (ConnectedComponents (U n))]
    (hcompact : ∀ n, IsCompact (U n)ᶜ) (E : J → Set M)
    (hregular : ∀ u : ∀ n, ConnectedComponents (U n),
      (∀ {i j : ℕ} (hij : i ≤ j), projection U hU hij (u j) = u i) →
        ∃ n l, ∀ q : U n, ConnectedComponents.mk q = u n → q.1 ∈ E l) :
    ∃ N, IsCompact (U N)ᶜ ∧ (U N)ᶜ ∪ ⋃ l, E l = univ := by
  let good : ∀ n, ConnectedComponents (U n) → Prop :=
    fun n c ↦ ∀ q : U n, ConnectedComponents.mk q = c → q.1 ∈ ⋃ l, E l
  have hgood : ∀ {i j : ℕ} (hij : i ≤ j) (a : ConnectedComponents (U j)),
      good i (projection U hU hij a) → good j a := by
    intro i j hij a ha q hq
    apply ha ⟨q.1, hU hij q.2⟩
    rw [← hq]
    rfl
  have hends : ∀ u : ∀ n, ConnectedComponents (U n),
      (∀ {i j : ℕ} (hij : i ≤ j), projection U hU hij (u j) = u i) →
        ∃ n, good n (u n) := by
    intro u hu
    obtain ⟨n, l, hl⟩ := hregular u hu
    exact ⟨n, fun q hq ↦ mem_iUnion.mpr ⟨l, hl q hq⟩⟩
  obtain ⟨N, hN⟩ := FiniteEndTreeCompactness.exists_uniform_level
    (projection U hU) (projection_refl U hU) (projection_trans U hU) good hgood hends
  refine ⟨N, hcompact N, eq_univ_of_forall fun q ↦ ?_⟩
  by_cases hq : q ∈ U N
  · exact Or.inr (hN (ConnectedComponents.mk ⟨q, hq⟩) ⟨q, hq⟩ rfl)
  · exact Or.inl hq

end SteklovLean.EndComponentCompactCover

/-- info: 'SteklovLean.EndComponentCompactCover.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndComponentCompactCover.projection

/-- info: 'SteklovLean.EndComponentCompactCover.projection_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndComponentCompactCover.projection_refl

/-- info: 'SteklovLean.EndComponentCompactCover.projection_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndComponentCompactCover.projection_trans

/-- info: 'SteklovLean.EndComponentCompactCover.exists_compact_cover_of_regular_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EndComponentCompactCover.exists_compact_cover_of_regular_branches
