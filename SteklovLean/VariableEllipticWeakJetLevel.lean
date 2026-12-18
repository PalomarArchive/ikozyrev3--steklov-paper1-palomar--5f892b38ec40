module

public import SteklovLean.VariableEllipticWeakJetState

@[expose] public section

/-!
# Finite levels of the recursive weak elliptic jet

This module supplies the index-safe skeleton of the arbitrary-order
bootstrap.  A word of level `n` is a newest-first direction list of length
exactly `n`.  Every word at level `n + 1` has a canonical head direction and
tail parent.  A `Step` contains the local third derivatives produced by the
elliptic gain and a new compact cutoff; `Step.succ` constructs the whole next
global level by honest relocalization.
-/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace SteklovLean.VariableEllipticWeakJetLevel

open WeakDeriv
open VariableEllipticWeakJetState

set_option autoImplicit false

/-- A newest-first direction word of exact finite length. -/
def DirectionWord (n : ℕ) :=
  {directions : List (Fin 2) // directions.length = n}

namespace DirectionWord

/-- Exact-length direction words are equivalent to coordinate functions on
`Fin n`.  This makes the finiteness of every bootstrap level explicit. -/
def equivFinFun (n : ℕ) : DirectionWord n ≃ (Fin n → Fin 2) where
  toFun word i := word.1.get (Fin.cast word.2.symm i)
  invFun f := ⟨List.ofFn f, by simp⟩
  left_inv word := by
    apply Subtype.ext
    rw [List.ext_get_iff]
    constructor
    · simpa using word.2.symm
    · intro i hi₁ hi₂
      simp
  right_inv f := by
    funext i
    simp

noncomputable instance (n : ℕ) : Fintype (DirectionWord n) :=
  Fintype.ofEquiv (Fin n → Fin 2) (equivFinFun n).symm

@[simp] theorem card (n : ℕ) : Fintype.card (DirectionWord n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFinFun n)]
  simp

def cons {n : ℕ} (k : Fin 2) (word : DirectionWord n) :
    DirectionWord (n + 1) :=
  ⟨k :: word.1, by simp [word.2]⟩

/-- Prepend a relative newest-first word to a fixed older word.  This is the
index map from a finite descendant tree back into the ambient global level. -/
def appendTo {n r : ℕ} (relative : DirectionWord r)
    (parent : DirectionWord n) : DirectionWord (n + r) :=
  ⟨relative.1 ++ parent.1, by
    simp only [List.length_append, relative.2, parent.2]
    omega⟩

@[simp] theorem appendTo_cons {n r : ℕ} (k : Fin 2)
    (relative : DirectionWord r) (parent : DirectionWord n) :
    appendTo (cons k relative) parent = cons k (appendTo relative parent) := by
  apply Subtype.ext
  rfl

@[simp] theorem appendTo_zero {n : ℕ} (relative : DirectionWord 0)
    (parent : DirectionWord n) : appendTo relative parent = parent := by
  apply Subtype.ext
  have hrelative : relative.1 = [] :=
    List.eq_nil_of_length_eq_zero relative.2
  simp [appendTo, hrelative]

private theorem ne_nil {n : ℕ} (word : DirectionWord (n + 1)) :
    word.1 ≠ [] := by
  intro h
  have hzero : word.1.length = 0 := by simp [h]
  have hlength := word.2
  omega

def head {n : ℕ} (word : DirectionWord (n + 1)) : Fin 2 :=
  word.1.head (by exact ne_nil word)

def tail {n : ℕ} (word : DirectionWord (n + 1)) : DirectionWord n :=
  ⟨word.1.tail, by
    have hlength := word.2
    rw [List.length_tail]
    omega⟩

theorem cons_head_tail {n : ℕ} (word : DirectionWord (n + 1)) :
    cons (head word) (tail word) = word := by
  apply Subtype.ext
  exact List.cons_head_tail (ne_nil word)

@[simp] theorem head_cons {n : ℕ} (k : Fin 2) (word : DirectionWord n) :
    head (cons k word) = k := rfl

@[simp] theorem tail_cons {n : ℕ} (k : Fin 2) (word : DirectionWord n) :
    tail (cons k word) = word := by
  apply Subtype.ext
  rfl

@[simp] theorem appendTo_head_tail {n r : ℕ}
    (relative : DirectionWord (r + 1)) (parent : DirectionWord n) :
    appendTo relative parent =
      cons (head relative) (appendTo (tail relative) parent) := by
  calc
    appendTo relative parent =
        appendTo (cons (head relative) (tail relative)) parent := by
          rw [cons_head_tail]
    _ = cons (head relative) (appendTo (tail relative) parent) :=
      appendTo_cons _ _ _

end DirectionWord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (w : Fin 2 → E)

/-- One global weak H² state for every direction word at a fixed order. -/
structure Level (n : ℕ) where
  state : DirectionWord n → GlobalWeakH2State μ w

namespace Level

@[ext] theorem ext {n : ℕ} {level₁ level₂ : Level μ w n}
    (hstate : level₁.state = level₂.state) : level₁ = level₂ := by
  cases level₁
  cases level₂
  simp_all

/-- One local analytic gain for every parent/direction pair, together with the
new cutoff that turns all children into global weak H² states. -/
structure Step {n : ℕ} (level : Level μ w n) (U : Set E) where
  cutoff : E → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ⊆ U
  data : ∀ word : DirectionWord n, ∀ k : Fin 2,
    GlobalWeakH2State.LocalThirdColumn μ w (level.state word) k U

namespace Step

/-- Construct the complete successor level by cutting off every locally
advanced child.  No local derivative is promoted to a global one. -/
def succ {n : ℕ} {level : Level μ w n} {U : Set E}
    (step : Step μ w level U) :
    Level μ w (n + 1) where
  state child :=
    let parent := DirectionWord.tail child
    let k := DirectionWord.head child
    GlobalWeakH2State.relocalizeAdvance μ w step.cutoff step.cutoff_smooth
      step.cutoff_compact step.cutoff_support (level.state parent) k
      (step.data parent k)

@[simp] theorem succ_state_cons {n : ℕ} {level : Level μ w n} {U : Set E}
    (step : Step μ w level U) (word : DirectionWord n) (k : Fin 2) :
    (step.succ μ w).state (DirectionWord.cons k word) =
      GlobalWeakH2State.relocalizeAdvance μ w
        step.cutoff step.cutoff_smooth step.cutoff_compact step.cutoff_support
        (level.state word) k (step.data word k) := by
  rfl

theorem succ_value_on_plateau {n : ℕ} {level : Level μ w n} {U : Set E}
    (step : Step μ w level U) (word : DirectionWord n) (k : Fin 2) {x : E}
    (hplateau : step.cutoff =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    ((step.succ μ w).state (DirectionWord.cons k word)).value x =
      (level.state word).gradient k x := by
  exact GlobalWeakH2State.relocalizeAdvance_value_on_plateau μ w
    step.cutoff step.cutoff_smooth step.cutoff_compact step.cutoff_support
    (level.state word) k (step.data word k) hplateau

theorem succ_gradient_on_plateau {n : ℕ} {level : Level μ w n} {U : Set E}
    (step : Step μ w level U) (word : DirectionWord n) (k j : Fin 2) {x : E}
    (hplateau : step.cutoff =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    ((step.succ μ w).state (DirectionWord.cons k word)).gradient j x =
      (level.state word).hessian j k x := by
  exact GlobalWeakH2State.relocalizeAdvance_gradient_on_plateau μ w
    step.cutoff step.cutoff_smooth step.cutoff_compact step.cutoff_support
    (level.state word) k j (step.data word k) hplateau

theorem succ_hessian_on_plateau {n : ℕ} {level : Level μ w n} {U : Set E}
    (step : Step μ w level U) (word : DirectionWord n) (k j i : Fin 2) {x : E}
    (hplateau : step.cutoff =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    ((step.succ μ w).state (DirectionWord.cons k word)).hessian j i x =
      (step.data word k).third j i x := by
  exact GlobalWeakH2State.relocalizeAdvance_hessian_on_plateau μ w
    step.cutoff step.cutoff_smooth step.cutoff_compact step.cutoff_support
    (level.state word) k j i (step.data word k) hplateau

end Step

end Level

end SteklovLean.VariableEllipticWeakJetLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_cons

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_zero

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_head_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.DirectionWord.appendTo_head_tail

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.Level.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.Level.ext

/-- info: 'SteklovLean.VariableEllipticWeakJetLevel.Level.Step.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevel.Level.Step.succ
