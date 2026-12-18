module

public import Mathlib.Order.KonigLemma

@[expose] public section

/-! # A uniform level from regularity of every finite-component end branch

Kőnig's lemma is applied to the actual rejected components. No surjectivity
of projection maps, ready uniform level or finite global cover is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace SteklovLean.FiniteEndTreeCompactness

universe u
variable {C : ℕ → Type u} [∀ n, Finite (C n)]
  (π : {i j : ℕ} → i ≤ j → C j → C i)
  (hπid : ∀ i (a : C i), π (le_refl i) a = a)
  (hπcomp : ∀ {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (a : C k),
    π hij (π hjk a) = π (hij.trans hjk) a)
  (good : ∀ n, C n → Prop)
  (hgood : ∀ {i j : ℕ} (hij : i ≤ j) (a : C j), good i (π hij a) → good j a)

include hπid hπcomp hgood

/-- Arbitrarily deep rejected nodes yield an entire rejected coherent end.
Finite branching is inherited from the finite component sets themselves. -/
theorem exists_bad_branch (hbad : ∀ n, ∃ a : C n, ¬good n a) :
    ∃ u : ∀ n, C n,
      (∀ {i j : ℕ} (hij : i ≤ j), π hij (u j) = u i) ∧
      ∀ n, ¬good n (u n) := by
  classical
  let B : ℕ → Type u := fun n ↦ {a : C n // ¬good n a}
  letI : ∀ n, Nonempty (B n) := fun n ↦
    let ⟨a, ha⟩ := hbad n
    ⟨⟨a, ha⟩⟩
  let p : {i j : ℕ} → i ≤ j → B j → B i := fun {_ _} hij a ↦
    ⟨π hij a.1, fun ha ↦ a.2 (hgood hij a.1 ha)⟩
  obtain ⟨u, hu⟩ := exists_seq_forall_proj_of_forall_finite p
    (fun {_} a ↦ Subtype.ext (hπid _ a.1))
    (fun {_ _ _} hij hjk a ↦ Subtype.ext (hπcomp hij hjk a.1))
    (fun _ _ ↦ Set.toFinite _)
  refine ⟨fun n ↦ (u n).1, ?_, fun n ↦ (u n).2⟩
  intro i j hij
  exact congrArg Subtype.val (hu hij)

/-- If every coherent end eventually reaches a hereditary regular tail,
then one finite level works for ALL components at once. -/
theorem exists_uniform_level
    (hends : ∀ u : ∀ n, C n,
      (∀ {i j : ℕ} (hij : i ≤ j), π hij (u j) = u i) →
        ∃ n, good n (u n)) :
    ∃ n, ∀ a : C n, good n a := by
  classical
  by_contra h
  have hbad : ∀ n, ∃ a : C n, ¬good n a := by
    simpa only [not_exists, not_forall] using h
  obtain ⟨u, hu, hb⟩ := exists_bad_branch π hπid hπcomp good hgood hbad
  obtain ⟨n, hn⟩ := hends u hu
  exact hb n hn

/-- The uniform level persists on every later stage; no infinite branch
must be supplied for a particular node. -/
theorem exists_eventual_uniform_level
    (hends : ∀ u : ∀ n, C n,
      (∀ {i j : ℕ} (hij : i ≤ j), π hij (u j) = u i) →
        ∃ n, good n (u n)) :
    ∃ N, ∀ n, N ≤ n → ∀ a : C n, good n a := by
  obtain ⟨N, hN⟩ := exists_uniform_level π hπid hπcomp good hgood hends
  exact ⟨N, fun n hn a ↦ hgood hn a (hN (π hn a))⟩

end SteklovLean.FiniteEndTreeCompactness

/-- info: 'SteklovLean.FiniteEndTreeCompactness.exists_bad_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteEndTreeCompactness.exists_bad_branch

/-- info: 'SteklovLean.FiniteEndTreeCompactness.exists_uniform_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteEndTreeCompactness.exists_uniform_level

/-- info: 'SteklovLean.FiniteEndTreeCompactness.exists_eventual_uniform_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteEndTreeCompactness.exists_eventual_uniform_level
